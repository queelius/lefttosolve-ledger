import Repeated

/-!
# A star obstruction to joining three cycles

Give every gap of a cycle factor its cycle's color. A transition from
gap x to gap y uses the arc from x to the successor of y. Two transitions
through three different colors concatenate the three open cycles.

With common predecessors and successors, the absence of a two-step path
through three distinct colors forces every cross-color arc to touch a
single color. This first argument works for any number of colors ≥ 3.
The last theorem applies it to two-sided double Hall matrices.

Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
-/

namespace Repeated.ThreeCycles

variable {V K : Type} {f : V → K} {T : V → V → Prop}

def Meet (f : V → K) (T : V → V → Prop) : Prop :=
  ∀ x y, f x ≠ f y → ∃ z, T x z ∧ T y z

def NoTurn (f : V → K) (T : V → V → Prop) : Prop :=
  ∀ x y z, T x y → T y z → f x ≠ f y → f y ≠ f z → f x = f z

def Center (f : V → K) (T : V → V → Prop) (k : K) : Prop :=
  ∀ x y, T x y → f x ≠ f y → f x = k ∨ f y = k

private theorem outward (meet : Meet f T) (no : NoTurn f T)
    (none : ¬ ∃ k, Center f T k) (x : V) :
    ∃ y, T x y ∧ f x ≠ f y := by
  by_contra noExit
  apply none
  refine ⟨f x, ?_⟩
  intro a b edge ab
  by_cases bx : f b = f x
  · exact Or.inr bx
  obtain ⟨z, xz, bz⟩ := meet x b (Ne.symm bx)
  have xz' : f x = f z := by
    by_contra h
    exact noExit ⟨z, xz, h⟩
  exact Or.inl ((no a b z edge bz ab (by rwa [← xz'])).trans xz'.symm)

private theorem two_labels (no : NoTurn f T)
    (incoming : ∀ x, ∃ y, T y x ∧ f x ≠ f y)
    {u v w : V} (uv : T u v) (diff : f u ≠ f v) (uw : T u w) :
    f w = f u ∨ f w = f v := by
  obtain ⟨p, pu, up⟩ := incoming u
  by_cases wu : f w = f u
  · exact Or.inl wu
  exact Or.inr ((no p u w pu uw up.symm (Ne.symm wu)).symm.trans (no p u v pu uv up.symm diff))

private theorem shared (no : NoTurn f T)
    (outgoing : ∀ x, ∃ y, T x y ∧ f x ≠ f y)
    {u v w : V} (uw : T u w) (vw : T v w) (diff : f u ≠ f v) :
    f w = f u ∨ f w = f v := by
  by_cases wu : f w = f u
  · exact Or.inl wu
  by_cases wv : f w = f v
  · exact Or.inr wv
  obtain ⟨p, wp, sep⟩ := outgoing w
  exact (diff ((no u w p uw wp (Ne.symm wu) sep).trans (no v w p vw wp (Ne.symm wv) sep).symm)).elim

theorem star (u : V)
    (third : ∀ x y, f x ≠ f y → ∃ z, f z ≠ f x ∧ f z ≠ f y)
    (meet : Meet f T) (back : Meet f (flip T)) (no : NoTurn f T) :
    ∃ k, Center f T k := by
  by_contra none
  have out := outward meet no none
  have no' : NoTurn f (flip T) :=
    fun x y z xy yz h i => (no z y x yz xy i.symm h.symm).symm
  have none' : ¬ ∃ k, Center f (flip T) k := by
    rintro ⟨k, hk⟩
    exact none ⟨k, fun x y xy h => (hk y x xy h.symm).symm⟩
  have inc : ∀ x, ∃ y, T y x ∧ f x ≠ f y := outward back no' none'
  obtain ⟨v, uv, diff⟩ := out u
  obtain ⟨z, zu, zv⟩ := third u v diff
  obtain ⟨a, ua, za⟩ := meet u z zu.symm
  obtain ⟨b, vb, zb⟩ := meet v z zv.symm
  have au : f a = f u := by
    rcases shared no out ua za zu.symm with h|h
    · exact h
    exact ((two_labels no inc uv diff ua).elim
      (fun e => zu (h.symm.trans e)) (fun e => zv (h.symm.trans e))).elim
  have bv : f b = f v := by
    by_contra h
    have ub := no u v b uv vb diff (Ne.symm h)
    exact zu (((shared no out vb zb zv.symm).resolve_left h).symm.trans ub.symm)
  have bz := two_labels no inc za (by rwa [au]) zb
  rw [bv,au] at bz
  exact bz.elim zv.symm diff.symm

/-- Each cycle can be opened by deleting its edge at any specified gap.
The surviving list starts just after the gap and ends at the gap. -/
def Openings (R : V → V → Prop) (c : V → Fin 3) (s : V ≃ V) : Prop :=
  ∀ x, ∃ p : List V, p.Nodup ∧ p.IsChain R ∧
    p.head? = some (s x) ∧ p.getLast? = some x ∧ ∀ z, z ∈ p ↔ c z = c x

def gaps (R : V → V → Prop) (s : V ≃ V) (x y : V) : Prop := R x (s y)

variable {R : V → V → Prop} {c : V → Fin 3} {s : V ≃ V}

private theorem splice {x y z : V} (pieces : Openings R c s)
    (xy : gaps R s x y) (yz : gaps R s y z)
    (ab : c x ≠ c y) (bc : c y ≠ c z) (ac : c x ≠ c z) : Traceable R := by
  obtain ⟨a,na,pa,_,ta,ma⟩ := pieces x
  obtain ⟨b,nb,pb,hb,tb,mb⟩ := pieces y
  obtain ⟨d,nd,pd,hd,_,md⟩ := pieces z
  have middle : b ≠ [] := by rintro rfl; simp at hb
  refine ⟨(a ++ b) ++ d, ?_, ?_, ?_⟩
  · refine List.Nodup.append ?_ nd ?_
    · apply List.Nodup.append na nb
      exact List.disjoint_left.mpr fun i ha h => ab (((ma i).mp ha).symm.trans ((mb i).mp h))
    · apply List.disjoint_left.mpr
      intro i hi hj
      have iz := (md i).mp hj
      rcases List.mem_append.mp hi with h|h
      · exact ac (((ma i).mp h).symm.trans iz)
      · exact bc (((mb i).mp h).symm.trans iz)
  · have join : (a ++ b).IsChain R := by
      apply pa.append pb
      simpa [ta,hb] using (show R x (s y) from xy)
    apply join.append pd
    rw [List.getLast?_append_of_ne_nil a middle]
    simpa [tb,hd] using (show R y (s z) from yz)
  · intro i
    simp only [List.mem_append, ma, mb, md]
    omega

theorem center_of_no_path (onto : Function.Surjective c)
    (pieces : Openings R c s) (meet : Meet c (gaps R s))
    (back : Meet c (flip (gaps R s))) (no : ¬ Traceable R) :
    ∃ k, Center c (gaps R s) k := by
  obtain ⟨u, _⟩ := onto 0
  apply star u _ meet back
  · intro x y z xy yz ab bc
    by_contra ac
    exact no (splice pieces xy yz ab bc ac)
  · intro x y h
    have third : ∃ i : Fin 3, i ≠ c x ∧ i ≠ c y := by
      by_cases h0 : (0 : Fin 3) = c x ∨ (0 : Fin 3) = c y
      · by_cases h1 : (1 : Fin 3) = c x ∨ (1 : Fin 3) = c y
        · exact ⟨2, by omega⟩
        · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
    obtain ⟨i,hi⟩ := third
    obtain ⟨z,hz⟩ := onto i
    exact ⟨z, by rwa [hz]⟩

/-- Each pair of distinct rows has two distinct common columns. -/
def TwiceMeet (T : V → V → Prop) : Prop :=
  ∀ x y, x ≠ y → ∃ u v, u ≠ v ∧ T x u ∧ T y u ∧ T x v ∧ T y v

private theorem asMeet (h : TwiceMeet T) (f : V → K) : Meet f T := by
  intro x y ne
  obtain ⟨a,_,_,h₁,h₂,_⟩ := h x y (fun e => ne (congrArg f e))
  exact ⟨a,h₁,h₂⟩

private theorem two_columns [Fintype V] (h : Double R) : TwiceMeet R := by
  classical
  intro x y xy
  have size := Finset.card_pair xy
  have bound : 1 < (twice R {x,y}).card := by
    have := h {x,y} (by omega)
    omega
  have both (z : V) (hz : z ∈ twice R {x,y}) : R x z ∧ R y z := by
    obtain ⟨i,hi,j,hj,ij,ri,rj⟩ := mem_twice.mp hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · exact (ij rfl).elim
    · exact ⟨ri,rj⟩
    · exact ⟨rj,ri⟩
    · exact (ij rfl).elim
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp bound
  exact ⟨u,v,ne,(both u hu).1,(both u hu).2,both v hv⟩

private theorem two_forward (h : TwiceMeet R) (s : V ≃ V) : TwiceMeet (gaps R s) := by
  intro x y xy
  obtain ⟨a,b,ne,u,v,w,z⟩ := h x y xy
  refine ⟨s.symm a,s.symm b,s.symm.injective.ne ne,?_⟩
  simpa [gaps] using And.intro u (And.intro v (And.intro w z))

private theorem two_backward (h : TwiceMeet (flip R)) (s : V ≃ V) :
    TwiceMeet (flip (gaps R s)) :=
  fun x y xy => h (s x) (s y) (s.injective.ne xy)

private theorem can_only_touch_center {k : K} (hub : Center f T k)
    {x y z : V} (a : f x ≠ k) (b : f y ≠ k) (diff : f x ≠ f y)
    (xz : T x z) (yz : T y z) : f z = k := by
  by_cases p : f x = f z
  · exact (hub y z yz (fun q => diff (p.trans q.symm))).resolve_left b
  exact (hub x z xz p).resolve_left a

private theorem distinct_contacts (no : NoTurn f T)
    {x y z w : V} (xk : f x ≠ f z) (ky : f z ≠ f y)
    (xy : f x ≠ f y) (xz : T x z) (wy : T w y) : z ≠ w := by
  rintro rfl
  exact xy (no x _ y xz wy xk ky)

/-- For any two gaps of different noncentral colors, there must be
two distinct common entries and two distinct common exits. The four
gaps all belong to the central cycle. -/
def Four (f : V → K) (T : V → V → Prop) (k : K) : Prop :=
  ∀ x y, f x ≠ k → f y ≠ k → f x ≠ f y →
    ∃ a b d e, [a,b,d,e].Nodup ∧ f a = k ∧ f b = k ∧ f d = k ∧ f e = k ∧
      T x a ∧ T y a ∧ T x b ∧ T y b ∧ T d x ∧ T d y ∧ T e x ∧ T e y

theorem four {k : K} (hub : Center f T k) (no : NoTurn f T)
    (front : TwiceMeet T) (back : TwiceMeet (flip T)) : Four f T k := by
  intro x y a b xy
  have diff : x ≠ y := fun e => xy (congrArg f e)
  obtain ⟨u,v,uv,xu,yu,xv,yv⟩ := front _ _ diff
  obtain ⟨w,z,wz,wx,wy,zx,zy⟩ := back _ _ diff
  have opp : Center f (flip T) k := fun i j r h => (hub j i r h.symm).symm
  have uk := can_only_touch_center hub a b xy xu yu
  have vk := can_only_touch_center hub a b xy xv yv
  have wk := can_only_touch_center opp a b xy wx wy
  have zk := can_only_touch_center opp a b xy zx zy
  have ux : f x ≠ f u := by rwa [uk]
  have uy : f u ≠ f y := by rw [uk]; exact b.symm
  have vx : f x ≠ f v := by rwa [vk]
  have vy : f v ≠ f y := by rw [vk]; exact b.symm
  have uw := distinct_contacts no ux uy xy xu wy
  have uz := distinct_contacts no ux uy xy xu zy
  have vw := distinct_contacts no vx vy xy xv wy
  have vz := distinct_contacts no vx vy xy xv zy
  exact ⟨u,v,w,z,by simp [uv,wz,uw,uz,vw,vz],uk,vk,wk,zk,xu,yu,xv,yv,wx,wy,zx,zy⟩

/-- The star obstruction holds for any choice of three covering cycles.
The conclusion uses the actual matrix for the center and gap coordinates
for the four contacts. -/
theorem obstruction [Fintype V] (onto : Function.Surjective c)
    (pieces : Openings R c s) (forward : Double R) (backward : Double (flip R))
    (no : ¬ Traceable R) :
    ∃ k, Center c R k ∧ Four c (gaps R s) k := by
  have out := two_forward (two_columns forward) s
  have inc := two_backward (two_columns backward) s
  obtain ⟨k,h⟩ := center_of_no_path onto pieces (asMeet out _) (asMeet inc _) no
  have turn : NoTurn c (gaps R s) := by
    intro x y z xy yz ab bc
    by_contra ac
    exact no (splice pieces xy yz ab bc ac)
  refine ⟨k,?_,four h turn out inc⟩
  intro x y edge diff
  have col : c (s.symm y) = c y := by
    obtain ⟨p,_,_,head,_,mem⟩ := pieces (s.symm y)
    rw [s.apply_symm_apply] at head
    obtain ⟨xs,rfl⟩ := List.head?_eq_some_iff.mp head
    exact ((mem y).mp (by simp)).symm
  have adj : gaps R s x (s.symm y) := by simpa [gaps] using edge
  have := h x _ adj (by rwa [col])
  rwa [col] at this

end Repeated.ThreeCycles
#print axioms Repeated.ThreeCycles.star
#print axioms Repeated.ThreeCycles.center_of_no_path
#print axioms Repeated.ThreeCycles.obstruction
