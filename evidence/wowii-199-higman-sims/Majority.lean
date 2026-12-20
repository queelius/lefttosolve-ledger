import Mathlib

/-!
# The strict-majority obstruction

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026.
Apache-2.0.

A set in a triangle-free graph cannot have a strict majority at both
middle vertices of a three-edge walk between its members. A single
matching neighbor then distinguishes vertices within one label.
-/

namespace ThinJoins

open Finset SimpleGraph

variable {I V : Type} {G : SimpleGraph V}

/-- The graph has no triangles, stated in terms of edges. -/
def NoTriangles (G : SimpleGraph V) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False

/-- Every vertex that sees the set sees a strict majority of the set.
This imposes no requirement at vertices having no neighbor in the set. -/
def MajoritySet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  ∀ v, (∃ x ∈ S, G.Adj v x) → S.card < 2 * (S.filter (G.Adj v)).card

lemma same_label [DecidableRel G.Adj] {S : Finset V} (hs : MajoritySet G S)
    (ht : NoTriangles G) (label : V → I)
    (walk : ∀ x y, label x ≠ label y → ∃ u v, G.Adj x u ∧ G.Adj u v ∧ G.Adj v y)
    {x y : V} (hx : x ∈ S) (hy : y ∈ S) : label x = label y := by
  classical
  by_contra h
  obtain ⟨u, v, hxu, huv, hvy⟩ := walk x y h
  have hu := hs u ⟨x, hx, hxu.symm⟩
  have hv := hs v ⟨y, hy, hvy⟩
  have disj : Disjoint (S.filter (G.Adj u)) (S.filter (G.Adj v)) := by
    rw [Finset.disjoint_left]
    intro z hzu hzv
    exact ht u v z huv (mem_filter.mp hzu).2 (mem_filter.mp hzv).2
  have sub : S.filter (G.Adj u) ∪ S.filter (G.Adj v) ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have b := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint disj] at b
  omega

/-- It suffices to have the two structural properties on an arbitrary label set. -/
theorem obstruction [DecidableRel G.Adj] (ht : NoTriangles G) (label : V → I)
    (walk : ∀ x y, label x ≠ label y → ∃ u v, G.Adj x u ∧ G.Adj u v ∧ G.Adj v y)
    (private_neighbor : ∀ x, ∃ y, G.Adj y x ∧
      ∀ z, G.Adj y z → label z = label x → z = x)
    (S : Finset V) (hs : MajoritySet G S) : S.card ≤ 1 := by
  by_contra! large
  obtain ⟨x, hx, _⟩ := Finset.one_lt_card.mp large
  obtain ⟨y, hy, uniq⟩ := private_neighbor x
  have sub : S.filter (G.Adj y) ⊆ {x} := by
    intro z hz
    obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
    exact mem_singleton.mpr (uniq z hyz (same_label hs ht label walk hzS hx))
  have bound := Finset.card_le_card sub
  rw [Finset.card_singleton] at bound
  have maj := hs y ⟨x, hx, hy⟩
  omega

/-- Base data needed for the obstruction alone. The degree and tree
calculations in the note use additional structure. -/
structure Template (I : Type) where
  edge : I → I → Prop
  symm : ∀ i j, edge i j → edge j i
  loopless : ∀ i, ¬edge i i
  triangle : ∀ i j k, edge i j → edge i k → edge j k → False
  mate : I → I
  paired : ∀ i, edge i (mate i)
  involution : ∀ i, mate (mate i) = i
  route : ∀ i j, i ≠ j → ∃ u v,
    (edge i u ∧ mate i ≠ u) ∧ (edge u v ∧ mate u ≠ v) ∧ (edge v j ∧ mate v ≠ j)

namespace Template

variable (B : Template I)

/-- Retain all edges on the ordinary joins and require equal indices on matched joins. -/
def expand (m : ℕ) : SimpleGraph (I × Fin m) where
  Adj x y := B.edge x.1 y.1 ∧ (B.mate x.1 = y.1 → x.2 = y.2)
  symm := by
    constructor
    rintro x y ⟨h, e⟩
    refine ⟨B.symm _ _ h, fun eq => (e ?_).symm⟩
    rw [← eq, B.involution]
  loopless := ⟨fun x h => B.loopless x.1 h.1⟩

theorem triangle_free (m : ℕ) : NoTriangles (B.expand m) :=
  fun x y z hxy hxz hyz => B.triangle x.1 y.1 z.1 hxy.1 hxz.1 hyz.1

theorem rigid (m : ℕ) [DecidableRel (B.expand m).Adj]
    (S : Finset (I × Fin m)) (hs : MajoritySet (B.expand m) S) : S.card ≤ 1 := by
  refine obstruction (B.triangle_free m) Prod.fst ?_ ?_ S hs
  · intro x y hxy
    obtain ⟨u, v, ⟨a, b⟩, ⟨c, d⟩, e, f⟩ := B.route x.1 y.1 hxy
    exact ⟨(u,x.2), (v,y.2), ⟨a, fun h => (b h).elim⟩,
      ⟨c, fun h => (d h).elim⟩, ⟨e, fun h => (f h).elim⟩⟩
  · intro x
    refine ⟨(B.mate x.1,x.2), ⟨B.symm _ _ (B.paired _), fun _ => rfl⟩, ?_⟩
    intro z hz he
    exact Prod.ext he (hz.2 ((B.involution x.1).trans he.symm)).symm

end Template


/-- A second way to distinguish the labels. It applies to incidence joins
where two distinct vertices in a class share less than half of a designated
neighborhood. The sets R may depend on x and have different sizes. -/
theorem codegree_obstruction [DecidableRel G.Adj] (ht : NoTriangles G) (label : V → I)
    (walk : ∀ x y, label x ≠ label y → ∃ u v, G.Adj x u ∧ G.Adj u v ∧ G.Adj v y)
    (low : ∀ x, ∃ R : Finset V, (∀ y ∈ R, G.Adj y x) ∧
      ∀ z, label z = label x → z ≠ x → 2 * (R.filter (fun y => G.Adj y z)).card < R.card)
    (S : Finset V) (hs : MajoritySet G S) : S.card ≤ 1 := by
  classical
  by_contra! large
  obtain ⟨x, hx, _⟩ := Finset.one_lt_card.mp large
  obtain ⟨R, hit, sparse⟩ := low x
  let T := S.erase x
  have pos : T.Nonempty := by
    rw [← Finset.card_ne_zero]
    change (S.erase x).card ≠ 0
    rw [Finset.card_erase_of_mem hx]
    omega
  have at_y (y : V) (hy : y ∈ R) : T.card ≤ 2 * (T.filter (G.Adj y)).card := by
    have seen := hit y hy
    have full := hs y ⟨x, hx, seen⟩
    have eq : T.filter (G.Adj y) = (S.filter (G.Adj y)).erase x := by
      ext z
      simp [T, and_assoc]
    rw [eq, Finset.card_erase_of_mem (mem_filter.mpr ⟨hx, seen⟩)]
    change (S.erase x).card ≤ _
    rw [Finset.card_erase_of_mem hx]
    omega
  have at_z (z : V) (hz : z ∈ T) :
      2 * (R.filter (fun y => G.Adj y z)).card < R.card := by
    obtain ⟨ne, hzS⟩ := mem_erase.mp hz
    exact sparse z (same_label hs ht label walk hzS hx) ne
  have double :
      ∑ y ∈ R, (T.filter (G.Adj y)).card =
      ∑ z ∈ T, (R.filter (fun y => G.Adj y z)).card := by
    have count (F : Finset V) (p : V → Prop) [DecidablePred p] :
        (F.filter p).card = ∑ a ∈ F, if p a then 1 else 0 := by
      simpa only [Nat.cast_id] using (Finset.natCast_card_filter (R := ℕ) p F)
    simp only [count]
    rw [Finset.sum_comm]
  have le := Finset.sum_le_sum at_y
  have lt := Finset.sum_lt_sum_of_nonempty pos at_z
  rw [← Finset.mul_sum, double, Finset.sum_const, smul_eq_mul] at le
  rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, Nat.mul_comm T.card] at lt
  exact (Nat.not_lt_of_ge le) lt

private def fullTable : ℕ :=
  0x1f40edf7402400000000000de001dd2668048200000000052741c7009e300140000000003c1ec22330609820000000000638b2b80c0e061080000000bd0000036668d810180000003a28006249032d2a40000000055180029931845140a000000064e00054ac90150090600000280b8138000383cd8100000001864864800a0554a48400000030d20a9002189848222400000510710a868002c46002a000002b1430c1100510c45404000005218a1508c0860442890000004ac14492504042421380000006168484d81000a413042000004c321b03044204410e080000036215500a2140140c212000001d88682044a4804080cc000006484a624310a00400570000bc8000000002b591b8c0040054a800000024ce064320888003a300000007114302b115000065500000004ab182830203201807800000d800007aae30000287200000a2801228c290068030c900000710024a41280b10061118000114988010525480201b1800003120240620a484180620e000020b05809802401a4051640000442c60800322814204c290000168230101422462004ac08000491284108221a28002d84000064409124402050d00549200002a45048810202c44036208000588142440820120e2801b00168000000b341c0c20180618063000000500f1b0202300c600c880000188c21821c05010d0205800038004196411050212811a00010c008895200c2830483090000c005221490824842601c40004502018121064481d00428800484220111885060268048300026202801083286048182700003820050107a00305300524000121840410444a1868806900000145c0010069432808981101800004c40c42881b014300c0060000c090c00568884c108184300030200a80b09102a088602a000c0008a050c90891203083400110008964108a08288580850006100091884a1050902a090802802008a80a298a028a00c00000612089640a2025204504880301000851221c902490080601400060704c04d0089a021010440011068a044aa0160111010900208051230648143100a008a0009004e060352016202018120080204270263102480c2009400240041948c09208921500a00200083d008c40434042821e08000003292094404934040c008900002608651c4050a042002400480222588950142241444004020021c128c23025021824001100018426560a02c404201100081014344923404409412009400001019aa41880e00a50200810000cd80c12842288601402000080b114c2418141432000a200000483ca0e02419028820100200034a82e44054400c00c00804000ae2fffff80000000000000000001f80007fff80000000000000018780078007ff80000000000014470047007007fc0000000001804e004e04e0603f0000000012229024182901830f800000012140c12842480628c7000000112403405402c119484c00000109242408a0834444a2a0000010a1280c05142050670500000114058140283202c988500000110a24218140a031148a8000014204490494018ca20c900000180116010ca06c09a12080000108c109130184084343c000001410312026120d22021980000180209821311920a5120800001111808a28414104c443800001240228942088b4081960000010c08522408454901913000001209414021850aa102660000014088a0890a2121422d080000100000000000000000007ffffe

private def pairedTable : ℕ :=
  0x5c7523a1a5a2c8944c3476f349495139e4c854ab50296ea5cb0f6ea7133df15530635111817a5ae858ad581da84738da331481fd38871c610641b2a220b1261c3c58c0b7a04bb554fa2346ef9832ae1bb6564bb04678001


/-! ## The 100-label example -/

namespace Example

abbrev Label := Fin 100

/-- One hundred little-endian 100-bit rows. -/
def row (i : Label) : ℕ := (fullTable >>> (100 * i.val)) % 2^100

def mate (i : Label) : Label :=
  ⟨((pairedTable >>> (7 * i.val)) % 128) % 100, Nat.mod_lt _ (by decide)⟩

def edge (i j : Label) : Prop := (row i).testBit j.val = true

instance : DecidableRel edge :=
  fun i j => inferInstanceAs (Decidable ((row i).testBit j.val = true))

def solid (i : Label) : ℕ := row i ^^^ 2^(mate i).val

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem labels : ∀ i : Label, ¬ edge i i ∧ edge i (mate i) ∧ mate (mate i) = i := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 8000 in
theorem pairs : ∀ i j : Label,
    (edge i j → edge j i ∧ row i &&& row j = 0) ∧
    (i ≠ j → (solid i &&& (row j ||| 2^j.val) ≠ solid i) ∧
      (¬ edge i j → solid i &&& solid j ≠ 0)) := by
  decide +kernel


lemma high {k : ℕ} (hk : ¬ k < 100) (i : Label) : (solid i).testBit k = false := by
  have hm : (mate i).val ≠ k := fun h => hk (h ▸ (mate i).isLt)
  unfold solid row
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
  simp [hk, hm]

lemma bit (i j : Label) :
    (solid i).testBit j.val = true ↔ edge i j ∧ mate i ≠ j := by
  by_cases h : mate i = j
  · subst j
    have hp : (row i).testBit (mate i).val = true := (labels i).2.1
    simp [solid, Nat.testBit_xor, hp]
  · have h' : (mate i).val ≠ j.val := fun H => h (Fin.ext H)
    simp [solid, Nat.testBit_xor, h', h, edge]

lemma free_neighbor (i j : Label) (h : i ≠ j) :
    ∃ u, (edge i u ∧ mate i ≠ u) ∧ u ≠ j ∧ ¬edge u j := by
  by_contra! bad
  refine ((pairs i j).2 h).1 (Nat.eq_of_testBit_eq ?_)
  intro k
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hit : (solid i).testBit k = true
  · have hk : k < 100 := by
      by_contra large
      rw [high large] at hit
      contradiction
    let u : Label := ⟨k, hk⟩
    by_cases hu : u = j
    · have hv : j.val = k := congrArg Fin.val hu.symm
      simp [hit, hv]
    · have hed := bad u ((bit i u).mp hit) hu
      have h' : (row j).testBit k = true := ((pairs u j).1 hed).1
      simp [hit, h']
  · simp [Bool.eq_false_of_not_eq_true hit]

lemma shared_neighbor (i j : Label) (h : i ≠ j) (hn : ¬ edge i j) :
    ∃ v, (edge i v ∧ mate i ≠ v) ∧ (edge j v ∧ mate j ≠ v) := by
  by_contra! bad
  refine ((pairs i j).2 h).2 hn (Nat.eq_of_testBit_eq ?_)
  intro k
  rw [Nat.testBit_and]
  by_cases hk : k < 100
  · let v : Label := ⟨k, hk⟩
    have both : ¬ ((solid i).testBit k = true ∧ (solid j).testBit k = true) :=
      fun t => ((bit j v).mp t.2).2 (bad v ((bit i v).mp t.1) ((bit j v).mp t.2).1)
    simp [Bool.eq_false_of_not_eq_true (mt (Bool.and_eq_true _ _).mp both)]
  · simp [high hk]

def base : Template Label where
  edge := edge
  symm := fun i j h => ((pairs i j).1 h).1
  loopless := fun i => (labels i).1
  triangle := by
    intro i j k a b c
    have d := congrArg (fun n : ℕ => n.testBit k.val) ((pairs i j).1 a).2
    unfold edge at b c
    simp [Nat.testBit_and, b, c] at d
  mate := mate
  paired := fun i => (labels i).2.1
  involution := fun i => (labels i).2.2
  route := by
    intro i j h
    obtain ⟨u, hi, hu, h'⟩ := free_neighbor i j h
    obtain ⟨v, hv, hj, ne⟩ := shared_neighbor u j hu h'
    refine ⟨u, v, hi, hv, ((pairs j v).1 hj).1, ?_⟩
    intro hmv
    exact ne (hmv ▸ (labels v).2.2)

/-- In every expansion, some open neighborhood meets a given nonsingleton set
in a positive number of vertices, at most half of the set. -/
theorem witness (m : ℕ) [DecidableRel (base.expand m).Adj]
    (S : Finset (Label × Fin m)) (large : 2 ≤ S.card) :
    ∃ v, 0 < (S.filter ((base.expand m).Adj v)).card ∧
      2 * (S.filter ((base.expand m).Adj v)).card ≤ S.card := by
  by_contra! h
  suffices MajoritySet (base.expand m) S from (show ¬ S.card ≤ 1 by omega) (base.rigid m S this)
  rintro v ⟨x, hx, hv⟩
  exact h v (Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hv⟩⟩)

theorem triangle_free (m : ℕ) : NoTriangles (base.expand m) := base.triangle_free m

end Example
end ThinJoins
