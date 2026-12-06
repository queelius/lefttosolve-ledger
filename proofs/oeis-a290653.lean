import OMAStatements.S_oeis_a290653

/-!
Complete self-contained proof of OEIS A290653 (Tutte's 1948 conjecture / Drápal and Hämäläinen 2010):
the smallest nontrivial perfect dissection of an equilateral triangle into integer-sided equilateral
triangles has size 15 (`IsLeast {n : ℕ | 2 ≤ n ∧ HasPerfectDissection n} 15`).

Proof architecture:
1. Existence (`n = 15`): side-39 oblique-coordinate construction of Drápal and Hämäläinen
   (arXiv:0910.5199, Figure 8), adapted from the integer oblique coordinates shared by @HainanZhao
   and upstream reduction `reductions/oeis-a290653.R1.lean`.
2. Geometric alignment: every tile in a dissection of an equilateral triangle `S` is a translate
   of a signed scalar multiple of `S`, proved via a 60-degree linear rotation and extreme-vertex
   analysis on any hypothetical set of unaligned tiles.
3. Horizontal-sweep reduction and canonical trace normalizer: every aligned dissection reduces via
   an oblique homeomorphism and critical-height slab slicing to an alternating horizontal-segment
   rewrite sequence (`ValidRawSeq`), normalized by well-founded lexicographic adjacent swaps into a
   canonical `ValidTrace`.
4. Linear-combination certificate verification (`2 <= n <= 14`): a verified single-pass DFS checker
   (`checkN_sound`) refutes all 4,739 pruned combinatorial leaves across `n = 2..14` via kernel
   `decide` using compact integer linear-combination witnesses.
-/

namespace OMA.P_oeis_a290653_Part1

open OMA.S_oeis_a290653

/-- Coordinates in a basis of two unit vectors meeting at sixty degrees. -/
theorem oblique_chart :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] Plane, ∀ p q : ℝ × ℝ,
      dist (e p) (e q)^2 = (p.1-q.1)^2 + (p.1-q.1)*(p.2-q.2) + (p.2-q.2)^2 := by
  let f : (ℝ × ℝ) →ₗ[ℝ] Plane :=
    { toFun := fun p => WithLp.toLp 2 ![p.1+p.2/2, Real.sqrt 3*(p.2/2)]
      map_add' := by
        intro p q
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro k p
        ext i
        fin_cases i <;> simp <;> ring }
  let g (p : Plane) : ℝ × ℝ := (p 0-p 1/Real.sqrt 3,2*p 1/Real.sqrt 3)
  have nonzero : Real.sqrt 3 ≠ 0 := by positivity
  have left : Function.LeftInverse g f := by
    rintro ⟨x,y⟩
    apply Prod.ext
    · change (x+y/2)-Real.sqrt 3*(y/2)/Real.sqrt 3=x
      field_simp
      ring
    · change 2*(Real.sqrt 3*(y/2))/Real.sqrt 3=y
      field_simp
  have right : Function.RightInverse g f := by
    intro p
    ext i
    fin_cases i
    · change p 0-p 1/Real.sqrt 3+(2*p 1/Real.sqrt 3)/2=p 0
      ring
    · change Real.sqrt 3*((2*p 1/Real.sqrt 3)/2)=p 1
      field_simp
  let eqv := LinearEquiv.ofBijective f ⟨left.injective,right.surjective⟩
  refine ⟨eqv.toContinuousLinearEquiv,?_⟩
  intro p q
  change dist (f p) (f q)^2=_
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]
  simp only [Real.dist_eq,sq_abs]
  change ((p.1+p.2/2)-(q.1+q.2/2))^2 +
    (Real.sqrt 3*(p.2/2)-Real.sqrt 3*(q.2/2))^2 = _
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  linear_combination ((p.2-q.2)/2)^2 * sq

/-- Barycentric parameters for three lattice-axis vertices. -/
theorem hull_parameters (a b d : ℝ) :
    convexHull ℝ {(a,b),(a+d,b),(a,b+d)} =
      {p : ℝ × ℝ | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ p=(a+d*u,b+d*v)} := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro p hp
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
      rcases hp with rfl|rfl|rfl
      · exact ⟨0,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨1,0,by norm_num,by norm_num,by norm_num,by simp⟩
      · exact ⟨0,1,by norm_num,by norm_num,by norm_num,by simp⟩
    · rintro _ ⟨u,v,hu,hv,s,rfl⟩ _ ⟨x,y,hx,hy,t,rfl⟩ k l hk hl hkl
      refine ⟨k*u+l*x,k*v+l*y,by positivity,by positivity,?_,?_⟩
      · nlinarith [mul_nonneg hk (sub_nonneg.mpr s),mul_nonneg hl (sub_nonneg.mpr t)]
      · apply Prod.ext
        · change k*(a+d*u)+l*(a+d*x)=a+d*(k*u+l*x)
          linear_combination a*hkl
        · change k*(b+d*v)+l*(b+d*y)=b+d*(k*v+l*y)
          linear_combination b*hkl
  · rintro _ ⟨u,v,hu,hv,s,rfl⟩
    let w : Fin 3 → ℝ := ![1-u-v,u,v]
    let q : Fin 3 → ℝ × ℝ := ![(a,b),(a+d,b),(a,b+d)]
    let T : Set (ℝ × ℝ) := {(a,b),(a+d,b),(a,b+d)}
    have hw (i : Fin 3) (_ : i ∈ Finset.univ) : 0 ≤ w i := by
      fin_cases i <;> simp [w] <;> linarith
    have sw : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp [Fin.sum_univ_three,w]
      ring
    have hq (i : Fin 3) (_ : i ∈ Finset.univ) : q i ∈ convexHull ℝ T := by
      apply subset_convexHull
      fin_cases i <;> simp [q,T]
    have member := (convex_convexHull ℝ T).sum_mem hw sw hq
    have eq : (∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • q i) = (a+d*u,b+d*v) := by
      apply Prod.ext <;> simp [Fin.sum_univ_three,w,q] <;> ring
    rwa [eq] at member

/-- The sign of d determines which three closed halfplanes cut out the triangle. -/
theorem halfplanes_hull (a b d : ℝ) (hd : d≠0) :
    {p : ℝ × ℝ | if 0<d then a≤p.1 ∧ b≤p.2 ∧ p.1+p.2≤a+b+d
                          else p.1≤a ∧ p.2≤b ∧ a+b+d≤p.1+p.2} =
      convexHull ℝ {(a,b),(a+d,b),(a,b+d)} := by
  rw [hull_parameters]
  ext p
  obtain ⟨x,y⟩ := p
  by_cases pos : 0<d
  · simp only [Set.mem_ofPred_eq,if_pos pos]
    constructor
    · rintro ⟨hx,hy,hxy⟩
      refine ⟨(x-a)/d,(y-b)/d,div_nonneg (by linarith) pos.le,
        div_nonneg (by linarith) pos.le,?_,?_⟩
      · rw [←add_div,div_le_iff₀ pos]
        linarith
      · apply Prod.ext <;> dsimp <;> field_simp <;> ring
    · rintro ⟨u,v,hu,hv,hs,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨by nlinarith [mul_nonneg pos.le hu],by nlinarith [mul_nonneg pos.le hv],
        by nlinarith [mul_nonneg pos.le (sub_nonneg.mpr hs)]⟩
  · have neg : d < 0 := by rcases lt_or_gt_of_ne hd with h|h <;> linarith
    simp only [Set.mem_ofPred_eq,if_neg pos]
    constructor
    · rintro ⟨hx,hy,hxy⟩
      refine ⟨(x-a)/d,(y-b)/d,div_nonneg_of_nonpos (by linarith) neg.le,
        div_nonneg_of_nonpos (by linarith) neg.le,?_,?_⟩
      · rw [←add_div,div_le_iff_of_neg neg]
        linarith
      · apply Prod.ext <;> dsimp <;> field_simp <;> ring
    · rintro ⟨u,v,hu,hv,hs,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact ⟨by nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le hu],
        by nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le hv],
        by nlinarith [mul_nonpos_of_nonpos_of_nonneg neg.le (sub_nonneg.mpr hs)]⟩

theorem euclidean_tile (e : (ℝ × ℝ) ≃L[ℝ] Plane)
    (distSq : ∀ p q : ℝ × ℝ, dist (e p) (e q)^2 =
      (p.1-q.1)^2+(p.1-q.1)*(p.2-q.2)+(p.2-q.2)^2)
    (a b d : ℝ) (hd : d≠0) :
    IsEquilateralTriangle |d| (e '' convexHull ℝ {(a,b),(a+d,b),(a,b+d)}) := by
  have metric (u v : ℝ × ℝ)
      (eq : (u.1-v.1)^2+(u.1-v.1)*(u.2-v.2)+(u.2-v.2)^2=d^2) : dist (e u) (e v)=|d| := by
    have h := (distSq u v).trans eq
    exact (abs_of_nonneg dist_nonneg).symm.trans ((sq_eq_sq_iff_abs_eq_abs _ _).mp h)
  refine ⟨abs_pos.mpr hd, e (a,b),e (a+d,b),e (a,b+d),metric _ _ (by dsimp; ring),
    metric _ _ (by dsimp; ring),metric _ _ (by dsimp; ring),?_⟩
  change e.toLinearMap '' convexHull ℝ _ = _
  rw [LinearMap.image_convexHull]
  simp only [Set.image_insert_eq,Set.image_singleton]
  rfl

/-- The projections onto the three side normals are closed intervals, including both extrema. -/
theorem tile_projections (a b d : ℝ) :
    let S := convexHull ℝ {(a,b),(a+d,b),(a,b+d)}
    (Prod.fst '' S = Set.Icc (a+min 0 d) (a+max 0 d)) ∧
    (Prod.snd '' S = Set.Icc (b+min 0 d) (b+max 0 d)) ∧
    ((fun p : ℝ×ℝ => p.1+p.2) '' S = Set.Icc (a+b+min 0 d) (a+b+max 0 d)) := by
  let P : Set (ℝ×ℝ) := {(a,b),(a+d,b),(a,b+d)}
  have image (f : (ℝ×ℝ) →L[ℝ] ℝ) (c : ℝ)
      (h : f '' P = {c,c+d}) : f '' convexHull ℝ P = Set.Icc (c+min 0 d) (c+max 0 d) := by
    change f.toLinearMap '' convexHull ℝ P = _
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (f '' P) = _
    rw [h,convexHull_pair,segment_eq_uIcc]
    rcases le_total 0 d with pos|neg
    · simp [Set.uIcc_of_le (show c≤c+d by linarith),min_eq_left pos,max_eq_right pos]
    · simp [Set.uIcc_of_ge (show c+d≤c by linarith),min_eq_right neg,max_eq_left neg]
  refine ⟨image (ContinuousLinearMap.fst ℝ ℝ ℝ) a ?_,
    image (ContinuousLinearMap.snd ℝ ℝ ℝ) b ?_,
    image (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (a+b) ?_⟩
  all_goals
    ext x
    simp [P,Set.image_insert_eq,add_left_comm,add_comm]
    <;> tauto

/-- Under the three open projections each interior point goes to the open interval of
the corresponding support values. -/
theorem strict_support {S : Set (ℝ×ℝ)} {p : ℝ×ℝ} (hp : p∈interior S)
    {f : (ℝ×ℝ) →L[ℝ] ℝ} (onto : Function.Surjective f) {a b : ℝ}
    (bounds : f '' S = Set.Icc a b) : a < f p ∧ f p < b := by
  have inside := (f.isOpenMap onto).image_interior_subset S (Set.mem_image_of_mem f hp)
  rwa [bounds,interior_Icc] at inside

/-- Translating a set shifts the endpoints of any of its nonempty projection intervals. -/
theorem translate_support {S T : Set (ℝ×ℝ)} {w : ℝ×ℝ} (same : T=(fun p => p+w) '' S)
    (f : (ℝ×ℝ) →L[ℝ] ℝ) {a b c d : ℝ} (hab : a≤b)
    (source : f '' S = Set.Icc a b) (target : f '' T = Set.Icc c d) :
    c=a+f w ∧ d=b+f w := by
  have im : f '' T = (fun x => x+f w) '' (f '' S) := by
    rw [same,Set.image_image,Set.image_image]
    simp only [map_add]
  have shifted : (fun x : ℝ => x+f w) '' Set.Icc a b = Set.Icc (a+f w) (b+f w) := by
    ext x
    constructor
    · rintro ⟨z,⟨lo,hi⟩,rfl⟩
      exact ⟨by linarith,by linarith⟩
    · rintro ⟨lo,hi⟩
      exact ⟨x-f w,⟨by linarith,by linarith⟩,by ring⟩
  rw [source,target,shifted] at im
  have feasible : a+f w ≤ b+f w := by linarith
  have lo0 := Set.left_mem_Icc.mpr feasible
  have hi0 := Set.right_mem_Icc.mpr feasible
  rw [←im] at lo0 hi0
  have feasible' : c≤d := le_trans lo0.1 lo0.2
  have lo := Set.left_mem_Icc.mpr feasible'
  have hi := Set.right_mem_Icc.mpr feasible'
  rw [im] at lo hi
  exact ⟨le_antisymm lo0.1 lo.1,le_antisymm hi.2 hi0.2⟩

/-- A separating support line prevents the interiors of the two closed triangles from meeting. -/
theorem separated_tiles (a b d a' b' d' : ℝ)
    (gap : a+max 0 d ≤ a'+min 0 d' ∨ a'+max 0 d' ≤ a+min 0 d ∨
      b+max 0 d ≤ b'+min 0 d' ∨ b'+max 0 d' ≤ b+min 0 d ∨
      a+b+max 0 d ≤ a'+b'+min 0 d' ∨ a'+b'+max 0 d' ≤ a+b+min 0 d) :
    Disjoint (interior (convexHull ℝ {(a,b),(a+d,b),(a,b+d)}))
      (interior (convexHull ℝ {(a',b'),(a'+d',b'),(a',b'+d')})) := by
  let fx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fy := ContinuousLinearMap.snd ℝ ℝ ℝ
  let fs := fx+fy
  have sx : Function.Surjective fx := fun x => ⟨(x,0),rfl⟩
  have sy : Function.Surjective fy := fun y => ⟨(0,y),rfl⟩
  have ss : Function.Surjective fs := fun x => ⟨(x,0),show x+0=x by ring⟩
  obtain ⟨ix,iy,isum⟩ := tile_projections a b d
  obtain ⟨jx,jy,jsum⟩ := tile_projections a' b' d'
  apply Set.disjoint_left.mpr
  intro p hi hj
  rcases gap with h|h|h|h|h|h
  · exact (not_lt_of_ge h) ((strict_support hj sx jx).1.trans (strict_support hi sx ix).2)
  · exact (not_lt_of_ge h) ((strict_support hi sx ix).1.trans (strict_support hj sx jx).2)
  · exact (not_lt_of_ge h) ((strict_support hj sy jy).1.trans (strict_support hi sy iy).2)
  · exact (not_lt_of_ge h) ((strict_support hi sy iy).1.trans (strict_support hj sy jy).2)
  · exact (not_lt_of_ge h) ((strict_support hj ss jsum).1.trans (strict_support hi ss isum).2)
  · exact (not_lt_of_ge h) ((strict_support hi ss isum).1.trans (strict_support hj ss jsum).2)

/-- The three lower support values and one upper support value distinguish the signed
side length, so they detect both the size and the orientation under translation. -/
theorem translated_tiles (a b d a' b' d' : ℝ) (w : ℝ×ℝ)
    (same : convexHull ℝ {(a',b'),(a'+d',b'),(a',b'+d')} =
      (fun p => p+w) '' convexHull ℝ {(a,b),(a+d,b),(a,b+d)}) : d=d' := by
  let fx := ContinuousLinearMap.fst ℝ ℝ ℝ
  let fy := ContinuousLinearMap.snd ℝ ℝ ℝ
  let fs := fx+fy
  obtain ⟨ix,iy,isum⟩ := tile_projections a b d
  obtain ⟨jx,jy,jsum⟩ := tile_projections a' b' d'
  have ordered (s : ℝ) : s+min 0 d ≤ s+max 0 d :=
    add_le_add_right (le_trans (min_le_left _ _) (le_max_left _ _)) _
  obtain ⟨lx,hx⟩ := translate_support same fx (ordered a) ix jx
  obtain ⟨ly,_⟩ := translate_support same fy (ordered b) iy jy
  obtain ⟨ls,_⟩ := translate_support same fs (ordered (a+b)) isum jsum
  change a'+b'+min 0 d' = a+b+min 0 d + (fx w+fy w) at ls
  have total (z : ℝ) : min 0 z + max 0 z = z := by
    rcases le_total 0 z with pos|neg
    · simp [min_eq_left pos,max_eq_right pos]
    · simp [min_eq_right neg,max_eq_left neg]
  linarith [total d,total d']

/-- Certificate for the fifteen triangles with the oblique coordinates published on the team board.
All comparisons are exact. Each leaf of the subdivision gives a specific covering triangle. -/
theorem side39_data :
    ∃ t : Fin 15 → ℤ × ℤ × ℤ,
      (∀ i, (t i).2.2 ≠ 0) ∧ Function.Injective (fun i => (t i).2.2) ∧
      (∀ i, let (a,b,d) := t i
        0 ≤ a+min 0 d ∧ 0 ≤ b+min 0 d ∧ a+b+max 0 d ≤ 39) ∧
      (∀ i j, i ≠ j →
        let (a,b,d) := t i
        let (a',b',d') := t j
        a+max 0 d ≤ a'+min 0 d' ∨ a'+max 0 d' ≤ a+min 0 d ∨
        b+max 0 d ≤ b'+min 0 d' ∨ b'+max 0 d' ≤ b+min 0 d ∨
        a+b+max 0 d ≤ a'+b'+min 0 d' ∨ a'+b'+max 0 d' ≤ a+b+min 0 d) ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x+y ≤ 39 → ∃ i,
        let (a,b,d) := t i
        if 0<d then a≤x ∧ b≤y ∧ x+y≤(a+b+d:ℤ)
        else x≤a ∧ y≤b ∧ (a+b+d:ℤ)≤x+y := by
  let t : Fin 15 → ℤ × ℤ × ℤ := ![(0,0,20),(20,12,-12),(20,0,19),(8,20,-8),(8,12,5),(13,17,-5),(13,12,7),(20,19,-7),(8,17,3),(11,28,-11),(11,17,2),(13,19,-2),(11,19,9),(0,20,8),(0,28,11)]
  refine ⟨t,by decide,?_,by decide,by decide,?_⟩
  · change ∀ i j : Fin 15, (t i).2.2 = (t j).2.2 → i=j
    decide
  · intro x y hx hy hs
    let covered := ∃ i : Fin 15, let (a,b,d) := t i
                        if 0<d then a≤x ∧ b≤y ∧ x+y≤(a+b+d:ℤ)
                        else x≤a ∧ y≤b ∧ (a+b+d:ℤ)≤x+y
    change covered
    have tile0 (u : 0≤x) (v : 0≤y) (w : x+y≤20) : covered := by
      refine ⟨0,?_⟩
      rw [show t (0 : Fin 15) = (0,0,20) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile1 (u : x≤20) (v : y≤12) (w : 20≤x+y) : covered := by
      refine ⟨1,?_⟩
      rw [show t (1 : Fin 15) = (20,12,-12) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile2 (u : 20≤x) (v : 0≤y) (w : x+y≤39) : covered := by
      refine ⟨2,?_⟩
      rw [show t (2 : Fin 15) = (20,0,19) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile3 (u : x≤8) (v : y≤20) (w : 20≤x+y) : covered := by
      refine ⟨3,?_⟩
      rw [show t (3 : Fin 15) = (8,20,-8) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile4 (u : 8≤x) (v : 12≤y) (w : x+y≤25) : covered := by
      refine ⟨4,?_⟩
      rw [show t (4 : Fin 15) = (8,12,5) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile5 (u : x≤13) (v : y≤17) (w : 25≤x+y) : covered := by
      refine ⟨5,?_⟩
      rw [show t (5 : Fin 15) = (13,17,-5) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile6 (u : 13≤x) (v : 12≤y) (w : x+y≤32) : covered := by
      refine ⟨6,?_⟩
      rw [show t (6 : Fin 15) = (13,12,7) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile7 (u : x≤20) (v : y≤19) (w : 32≤x+y) : covered := by
      refine ⟨7,?_⟩
      rw [show t (7 : Fin 15) = (20,19,-7) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile8 (u : 8≤x) (v : 17≤y) (w : x+y≤28) : covered := by
      refine ⟨8,?_⟩
      rw [show t (8 : Fin 15) = (8,17,3) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile9 (u : x≤11) (v : y≤28) (w : 28≤x+y) : covered := by
      refine ⟨9,?_⟩
      rw [show t (9 : Fin 15) = (11,28,-11) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile10 (u : 11≤x) (v : 17≤y) (w : x+y≤30) : covered := by
      refine ⟨10,?_⟩
      rw [show t (10 : Fin 15) = (11,17,2) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile11 (u : x≤13) (v : y≤19) (w : 30≤x+y) : covered := by
      refine ⟨11,?_⟩
      rw [show t (11 : Fin 15) = (13,19,-2) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile12 (u : 11≤x) (v : 19≤y) (w : x+y≤39) : covered := by
      refine ⟨12,?_⟩
      rw [show t (12 : Fin 15) = (11,19,9) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile13 (u : 0≤x) (v : 20≤y) (w : x+y≤28) : covered := by
      refine ⟨13,?_⟩
      rw [show t (13 : Fin 15) = (0,20,8) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    have tile14 (u : 0≤x) (v : 28≤y) (w : x+y≤39) : covered := by
      refine ⟨14,?_⟩
      rw [show t (14 : Fin 15) = (0,28,11) from by decide]
      norm_num
      exact ⟨u,v,w⟩
    rcases le_or_gt x 11 with h0|h0
    · rcases le_or_gt y 17 with h1|h1
      · rcases le_or_gt (x+y) 20 with h2|h2
        · apply tile0 <;> linarith only [hx,hy,hs,h0,h1,h2]
        · rcases le_or_gt x 8 with h3|h3
          · apply tile3 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
          · rcases le_or_gt y 12 with h4|h4
            · apply tile1 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
            · rcases le_or_gt (x+y) 25 with h5|h5
              · apply tile4 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
              · apply tile5 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
      · rcases le_or_gt (x+y) 28 with h2|h2
        · rcases le_or_gt y 20 with h3|h3
          · rcases le_or_gt x 8 with h4|h4
            · rcases le_or_gt (x+y) 20 with h5|h5
              · apply tile0 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
              · apply tile3 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
            · apply tile8 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
          · apply tile13 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
        · rcases le_or_gt y 28 with h3|h3
          · apply tile9 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
          · apply tile14 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
    · rcases le_or_gt (x+y) 30 with h1|h1
      · rcases le_or_gt y 12 with h2|h2
        · rcases le_or_gt x 20 with h3|h3
          · rcases le_or_gt (x+y) 20 with h4|h4
            · apply tile0 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
            · apply tile1 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
          · apply tile2 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
        · rcases le_or_gt x 13 with h3|h3
          · rcases le_or_gt y 17 with h4|h4
            · rcases le_or_gt (x+y) 25 with h5|h5
              · apply tile4 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
              · apply tile5 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
            · apply tile10 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
          · apply tile6 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
      · rcases le_or_gt x 20 with h2|h2
        · rcases le_or_gt y 19 with h3|h3
          · rcases le_or_gt (x+y) 32 with h4|h4
            · rcases le_or_gt x 13 with h5|h5
              · apply tile11 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5]
              · rcases le_or_gt y 12 with h6|h6
                · apply tile1 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5,h6]
                · apply tile6 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4,h5,h6]
            · apply tile7 <;> linarith only [hx,hy,hs,h0,h1,h2,h3,h4]
          · apply tile12 <;> linarith only [hx,hy,hs,h0,h1,h2,h3]
        · apply tile2 <;> linarith only [hx,hy,hs,h0,h1,h2]

/-- A checked instance of the exact Euclidean predicate, including perfection up to translation. -/
theorem perfect_fifteen : HasPerfectDissection 15 := by
  classical
  obtain ⟨t,hnz,unique,contained,apart,covers⟩ := side39_data
  obtain ⟨e,distSq⟩ := oblique_chart
  let a (i : Fin 15) : ℝ := (t i).1
  let b (i : Fin 15) : ℝ := (t i).2.1
  let d (i : Fin 15) : ℝ := (t i).2.2
  let S (i : Fin 15) := convexHull ℝ {(a i,b i),(a i+d i,b i),(a i,b i+d i)}
  let outer := convexHull ℝ {((0:ℝ),(0:ℝ)),(39,0),(0,39)}
  have nonzero (i : Fin 15) : d i≠0 := by
    dsimp [d]
    exact_mod_cast hnz i
  have fits (i : Fin 15) : 0≤a i+min 0 (d i) ∧ 0≤b i+min 0 (d i) ∧
      a i+b i+max 0 (d i)≤39 := by
    have h := contained i
    obtain ⟨A,B,D⟩ := t i
    dsimp at h
    dsimp [a,b,d]
    exact_mod_cast h
  have gap (i j : Fin 15) (ne : i≠j) :
      a i+max 0 (d i) ≤ a j+min 0 (d j) ∨ a j+max 0 (d j) ≤ a i+min 0 (d i) ∨
      b i+max 0 (d i) ≤ b j+min 0 (d j) ∨ b j+max 0 (d j) ≤ b i+min 0 (d i) ∨
      a i+b i+max 0 (d i) ≤ a j+b j+min 0 (d j) ∨
      a j+b j+max 0 (d j) ≤ a i+b i+min 0 (d i) := by
    have h := apart i j ne
    dsimp [a,b,d]
    rcases ht : t i with ⟨A,B,D⟩
    rcases ht' : t j with ⟨A',B',D'⟩
    simp only [ht,ht'] at h ⊢
    exact_mod_cast h
  have outer_mem (p : ℝ×ℝ) : p∈outer ↔ 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2≤39 := by
    have H:= halfplanes_hull 0 0 39 (by norm_num)
    norm_num at H
    change p∈ convexHull ℝ _ ↔ _
    rw [←H]
    rfl
  have union_eq : (⋃ i, S i) = outer := by
    ext p
    rw [Set.mem_iUnion,outer_mem]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨hx,hy,hs⟩ := tile_projections (a i) (b i) (d i)
      have fx := Set.mem_image_of_mem Prod.fst hi
      have fy := Set.mem_image_of_mem Prod.snd hi
      have fs := Set.mem_image_of_mem (fun p : ℝ×ℝ => p.1+p.2) hi
      change p.1 ∈ Prod.fst '' convexHull ℝ _ at fx
      change p.2 ∈ Prod.snd '' convexHull ℝ _ at fy
      change p.1+p.2 ∈ (fun p : ℝ×ℝ => p.1+p.2) '' convexHull ℝ _ at fs
      rw [hx] at fx
      rw [hy] at fy
      rw [hs] at fs
      exact ⟨(fits i).1.trans fx.1,(fits i).2.1.trans fy.1,fs.2.trans (fits i).2.2⟩
    · rintro ⟨hx,hy,hs⟩
      obtain ⟨i,hi⟩ := covers p.1 p.2 hx hy hs
      refine ⟨i,?_⟩
      change p∈convexHull ℝ _
      rw [← halfplanes_hull (a i) (b i) (d i) (nonzero i)]
      rcases ht : t i with ⟨A,B,D⟩
      simp only [ht] at hi
      change (if 0<d i then a i≤p.1 ∧ b i≤p.2 ∧ p.1+p.2≤a i+b i+d i
                   else p.1≤a i ∧ p.2≤b i ∧ a i+b i+d i≤p.1+p.2)
      by_cases hD : 0<D
      · have hp : 0<d i := by dsimp [d]; simp only [ht]; exact_mod_cast hD
        rw [if_pos hp]
        simpa [a,b,d,ht,hD] using hi
      · have hp : ¬0<d i := by dsimp [d]; simp only [ht]; exact_mod_cast hD
        rw [if_neg hp]
        simpa [a,b,d,ht,hD] using hi
  let sides (i : Fin 15) := (t i).2.2.natAbs
  refine ⟨39,e '' outer,sides,fun i => e '' S i,?_,?_,?_,?_,?_⟩
  · have h := euclidean_tile e distSq 0 0 39 (by norm_num)
    norm_num [outer] at h ⊢
    exact h
  · intro i
    have eq : (sides i : ℝ)=|d i| := by simp [sides,d,Nat.cast_natAbs,Int.cast_abs]
    rw [eq]
    exact euclidean_tile e distSq _ _ _ (nonzero i)
  · rw [←Set.image_iUnion,union_eq]
  · intro i j ne
    have sep := separated_tiles (a i) (b i) (d i) (a j) (b j) (d j) (gap i j ne)
    change Disjoint (interior (e.toHomeomorph '' S i)) (interior (e.toHomeomorph '' S j))
    rw [←e.toHomeomorph.image_interior,←e.toHomeomorph.image_interior]
    exact Set.disjoint_image_of_injective e.injective sep
  · intro i j ne v he
    change e '' S j = (fun x => x+v) '' (e '' S i) at he
    have prior : S j=(fun p => p+e.symm v) '' S i := by
      apply (Set.image_injective.mpr e.injective)
      rw [he,Set.image_image,Set.image_image]
      simp only [map_add,e.apply_symm_apply]
    have eq := translated_tiles (a i) (b i) (d i) (a j) (b j) (d j) _ prior
    dsimp [d] at eq
    exact ne (unique (Int.cast_injective (α := ℝ) eq))


end OMA.P_oeis_a290653_Part1

namespace OMA.P_oeis_a290653_Part2

open Set OMA.S_oeis_a290653

/-- Counterclockwise 60-degree rotation on the Euclidean plane. -/
noncomputable def R60 : Plane →ₗ[ℝ] Plane where
  toFun x := WithLp.toLp 2
    ![(1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1,
      (Real.sqrt 3 / 2) * x 0 + (1 / 2 : ℝ) * x 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

lemma R60_apply_0 (x : Plane) :
    R60 x 0 = (1 / 2 : ℝ) * x 0 - (Real.sqrt 3 / 2) * x 1 := rfl

lemma R60_apply_1 (x : Plane) :
    R60 x 1 = (Real.sqrt 3 / 2) * x 0 + (1 / 2 : ℝ) * x 1 := rfl

lemma R60_sq (x : Plane) : R60 (R60 x) = R60 x - x := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1) -
      Real.sqrt 3 / 2 * (Real.sqrt 3 / 2 * x 0 + (1 / 2 : ℝ) * x 1) =
      ((1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1) - x 0
    linear_combination -(1 / 4 : ℝ) * x 0 * hsq
  · change Real.sqrt 3 / 2 * ((1 / 2 : ℝ) * x 0 - Real.sqrt 3 / 2 * x 1) +
      (1 / 2 : ℝ) * (Real.sqrt 3 / 2 * x 0 + (1 / 2 : ℝ) * x 1) =
      (Real.sqrt 3 / 2 * x 0 + (1 / 2 : ℝ) * x 1) - x 1
    linear_combination -(1 / 4 : ℝ) * x 1 * hsq

lemma R60_cube (x : Plane) : R60 (R60 (R60 x)) = -x := by
  rw [R60_sq (R60 x), R60_sq]
  abel

lemma R60_six (x : Plane) : R60^[6] x = x := by
  change R60 (R60 (R60 (R60 (R60 (R60 x))))) = x
  rw [R60_cube (R60 (R60 (R60 x))), R60_cube, neg_neg]

noncomputable def R60Inv : Plane →ₗ[ℝ] Plane := LinearMap.id - R60

lemma R60_comp_inv (x : Plane) : R60 (R60Inv x) = x := by
  change R60 (x - R60 x) = x
  rw [map_sub, R60_sq]; abel

lemma R60Inv_comp (x : Plane) : R60Inv (R60 x) = x := by
  change R60 x - R60 (R60 x) = x
  rw [R60_sq]; abel

lemma R60Inv_cube (x : Plane) : R60Inv (R60Inv (R60Inv x)) = -x := by
  have h2 : R60 (R60 (R60 (R60Inv (R60Inv (R60Inv x))))) = x := by
    rw [R60_comp_inv, R60_comp_inv, R60_comp_inv]
  rw [R60_cube] at h2
  exact neg_eq_iff_eq_neg.mp h2

lemma norm_sq_plane (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

lemma inner_plane (x y : Plane) : @inner ℝ Plane _ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

lemma R60_norm_sq (x : Plane) : ‖R60 x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [norm_sq_plane, norm_sq_plane, R60_apply_0, R60_apply_1]
  linear_combination (1 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) * hsq

lemma R60_norm (x : Plane) : ‖R60 x‖ = ‖x‖ := by
  have h := R60_norm_sq x
  have h1 : 0 ≤ ‖R60 x‖ := norm_nonneg _
  have h2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

lemma R60Inv_norm (x : Plane) : ‖R60Inv x‖ = ‖x‖ := by
  have h := R60_norm (R60Inv x)
  rw [R60_comp_inv] at h
  exact h.symm

lemma R60_inner_self (x : Plane) : @inner ℝ Plane _ (R60 x) x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [inner_plane, norm_sq_plane, R60_apply_0, R60_apply_1]
  ring

lemma R60_det (u : Plane) : u 0 * R60 u 1 - u 1 * R60 u 0 = (Real.sqrt 3 / 2) * ‖u‖ ^ 2 := by
  rw [norm_sq_plane, R60_apply_0, R60_apply_1]
  ring

/-- Given a unit vector u, express any vector w uniquely in the basis {u, R60 u}. -/
noncomputable def basisCoords (u w : Plane) : ℝ × ℝ :=
  ((2 / Real.sqrt 3) * (w 0 * R60 u 1 - w 1 * R60 u 0),
   (2 / Real.sqrt 3) * (u 0 * w 1 - u 1 * w 0))

lemma basisCoords_eq (u w : Plane) (hu : ‖u‖ = 1) :
    w = (basisCoords u w).1 • u + (basisCoords u w).2 • R60 u := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_plane u; rw [hu] at this; linarith
  have hdet : u 0 * R60 u 1 - u 1 * R60 u 0 = Real.sqrt 3 / 2 := by
    rw [R60_det, hu]; ring
  ext i; fin_cases i
  · change w 0 = (basisCoords u w).1 * u 0 + (basisCoords u w).2 * R60 u 0
    simp only [basisCoords]
    field_simp
    linear_combination -2 * w 0 * hdet
  · change w 1 = (basisCoords u w).1 * u 1 + (basisCoords u w).2 * R60 u 1
    simp only [basisCoords]
    field_simp
    linear_combination -2 * w 1 * hdet

lemma basisCoords_unique (u : Plane) (hu : ‖u‖ = 1) (a b : ℝ) :
    basisCoords u (a • u + b • R60 u) = (a, b) := by
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hdet : u 0 * R60 u 1 - u 1 * R60 u 0 = Real.sqrt 3 / 2 := by
    rw [R60_det, hu]; ring
  apply Prod.ext <;> simp only [basisCoords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · have : (a * u 0 + b * R60 u 0) * R60 u 1 - (a * u 1 + b * R60 u 1) * R60 u 0 =
        a * (Real.sqrt 3 / 2) := by linear_combination a * hdet
    rw [this]; field_simp
  · have : u 0 * (a * u 1 + b * R60 u 1) - u 1 * (a * u 0 + b * R60 u 0) =
        b * (Real.sqrt 3 / 2) := by linear_combination b * hdet
    rw [this]; field_simp

lemma basisCoords_add (u w₁ w₂ : Plane) :
    basisCoords u (w₁ + w₂) =
      ((basisCoords u w₁).1 + (basisCoords u w₂).1,
       (basisCoords u w₁).2 + (basisCoords u w₂).2) := by
  apply Prod.ext <;> simp only [basisCoords, PiLp.add_apply] <;> ring

lemma basisCoords_smul (u w : Plane) (t : ℝ) :
    basisCoords u (t • w) = (t * (basisCoords u w).1, t * (basisCoords u w).2) := by
  apply Prod.ext <;> simp only [basisCoords, PiLp.smul_apply, smul_eq_mul] <;> ring

lemma continuous_basisCoords (u : Plane) : Continuous (basisCoords u) := by
  unfold basisCoords
  refine Continuous.prodMk ?_ ?_
  · fun_prop
  · fun_prop

/-- Every equilateral triangle has a positively oriented unit-vector frame. -/
lemma equilateral_oriented {s : ℝ} {T : Set Plane} (hT : IsEquilateralTriangle s T) :
    ∃ (p u : Plane), ‖u‖ = 1 ∧ T = convexHull ℝ {p, p + s • u, p + s • R60 u} := by
  obtain ⟨hs, p, q, r, hpq, hqr, hrp, rfl⟩ := hT
  have hs0 : s ≠ 0 := hs.ne'
  let u : Plane := (1 / s) • (q - p)
  let w : Plane := (1 / s) • (r - p)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hs]
    rw [← dist_eq_norm, dist_comm, hpq, inv_mul_cancel₀ hs0]
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hs]
    rw [← dist_eq_norm, hrp, inv_mul_cancel₀ hs0]
  have hwu : ‖w - u‖ = 1 := by
    have heq : w - u = (1 / s) • (r - q) := by simp only [u, w]; rw [← smul_sub]; congr 1; abel
    rw [heq, norm_smul, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos hs, ← dist_eq_norm,
      dist_comm, hqr, inv_mul_cancel₀ hs0]
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_plane u; rw [hu] at this; linarith
  have hw2 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    have := norm_sq_plane w; rw [hw] at this; linarith
  have hwu2 : (w 0 - u 0) ^ 2 + (w 1 - u 1) ^ 2 = 1 := by
    have := norm_sq_plane (w - u); rw [hwu] at this
    simpa [PiLp.sub_apply] using this.symm
  have hdot : u 0 * w 0 + u 1 * w 1 = 1 / 2 := by linarith
  have hcross_sq : (u 0 * w 1 - u 1 * w 0) ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * hu2 + hw2 - (u 0 * w 0 + u 1 * w 1 + 1 / 2) * hdot - (1 / 4) * hsq
  have hcross := sq_eq_sq_iff_eq_or_eq_neg.mp hcross_sq
  have hq : q = p + s • u := by
    simp only [u, smul_smul, mul_one_div_cancel hs0, one_smul]; abel
  have hr : r = p + s • w := by
    simp only [w, smul_smul, mul_one_div_cancel hs0, one_smul]; abel
  rcases hcross with hc | hc
  · have hw_eq : w = R60 u := by
      ext i; fin_cases i
      · change w 0 = R60 u 0; rw [R60_apply_0]
        linear_combination u 0 * hdot - u 1 * hc - w 0 * hu2
      · change w 1 = R60 u 1; rw [R60_apply_1]
        linear_combination u 1 * hdot + u 0 * hc - w 1 * hu2
    refine ⟨p, u, hu, ?_⟩
    rw [hq, hr, hw_eq]
  · have hw_eq : w = R60Inv u := by
      ext i; fin_cases i
      · change w 0 = u 0 - R60 u 0
        rw [R60_apply_0]
        linear_combination u 0 * hdot - u 1 * hc - w 0 * hu2
      · change w 1 = u 1 - R60 u 1
        rw [R60_apply_1]
        linear_combination u 1 * hdot + u 0 * hc - w 1 * hu2
    refine ⟨p, w, hw, ?_⟩
    have hR60w : R60 w = u := by rw [hw_eq, R60_comp_inv]
    rw [hq, hr, hR60w]
    congr 1; ext x; simp; tauto

/-- Coordinate characterization of a positively oriented equilateral triangle and its interior. -/
lemma hull_eq_coords (p u : Plane) (hu : ‖u‖ = 1) (s : ℝ) (hs : 0 < s) :
    convexHull ℝ {p, p + s • u, p + s • R60 u} =
      {x : Plane | 0 ≤ (basisCoords u (x - p)).1 ∧ 0 ≤ (basisCoords u (x - p)).2 ∧
        (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 ≤ s} := by
  let S := {x : Plane | 0 ≤ (basisCoords u (x - p)).1 ∧ 0 ≤ (basisCoords u (x - p)).2 ∧
        (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 ≤ s}
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · have : x - x = (0 : ℝ) • u + (0 : ℝ) • R60 u := by simp
        simp only [S, Set.mem_setOf_eq, this, basisCoords_unique u hu]; exact ⟨le_rfl, le_rfl, by linarith⟩
      · have : p + s • u - p = s • u + (0 : ℝ) • R60 u := by simp
        simp only [S, Set.mem_setOf_eq, this, basisCoords_unique u hu]; exact ⟨hs.le, le_rfl, by linarith⟩
      · have : p + s • R60 u - p = (0 : ℝ) • u + s • R60 u := by simp
        simp only [S, Set.mem_setOf_eq, this, basisCoords_unique u hu]; exact ⟨le_rfl, hs.le, by linarith⟩
    · intro x hx y hy a b ha hb hab
      simp only [S, Set.mem_setOf_eq] at hx hy ⊢
      have hsub : a • x + b • y - p = a • (x - p) + b • (y - p) := by
        calc a • x + b • y - p = a • x + b • y - (a + b) • p := by rw [hab, one_smul]
        _ = a • (x - p) + b • (y - p) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsub, basisCoords_add, basisCoords_smul, basisCoords_smul]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  · intro x hx
    simp only [S, Set.mem_setOf_eq] at hx
    obtain ⟨h1, h2, h12⟩ := hx
    let α := (basisCoords u (x - p)).1
    let β := (basisCoords u (x - p)).2
    let w : Fin 3 → ℝ := ![(s - α - β) / s, α / s, β / s]
    let q : Fin 3 → Plane := ![p, p + s • u, p + s • R60 u]
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _; fin_cases i <;> simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
      · exact div_nonneg (by linarith) hs.le
      · exact div_nonneg h1 hs.le
      · exact div_nonneg h2 hs.le
    have hsum : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp [Fin.sum_univ_three, w]; field_simp [hs.ne']; ring
    have hq : ∀ i ∈ (Finset.univ : Finset (Fin 3)), q i ∈ convexHull ℝ {p, p + s • u, p + s • R60 u} := by
      intro i _; apply subset_convexHull; fin_cases i <;> simp [q]
    have hmem := (convex_convexHull ℝ _).sum_mem hw hsum hq
    have heq : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • q i = x := by
      have hx_rep := basisCoords_eq u (x - p) hu
      have hx' : x = p + α • u + β • R60 u := by
        calc x = p + (x - p) := by abel
        _ = p + (α • u + β • R60 u) := by rw [← hx_rep]
        _ = p + α • u + β • R60 u := by abel
      rw [Fin.sum_univ_three]
      simp [w, q, smul_add, smul_smul]
      have hs0 : s ≠ 0 := hs.ne'
      have h1' : (s - α - β) / s + α / s + β / s = 1 := by field_simp; ring
      have h2' : α / s * s = α := div_mul_cancel₀ α hs0
      have h3' : β / s * s = β := div_mul_cancel₀ β hs0
      rw [h2', h3', hx']
      calc ((s - α - β) / s) • p + ((α / s) • p + α • u) + ((β / s) • p + β • R60 u)
          = ((s - α - β) / s + α / s + β / s) • p + α • u + β • R60 u := by
            rw [add_smul, add_smul]; abel
      _ = p + α • u + β • R60 u := by rw [h1', one_smul]
    rwa [heq] at hmem

lemma mem_interior_hull_iff (p u : Plane) (hu : ‖u‖ = 1) (s : ℝ) (hs : 0 < s) (x : Plane) :
    x ∈ interior (convexHull ℝ {p, p + s • u, p + s • R60 u}) ↔
      0 < (basisCoords u (x - p)).1 ∧ 0 < (basisCoords u (x - p)).2 ∧
      (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 < s := by
  rw [hull_eq_coords p u hu s hs]
  let U := {x : Plane | 0 < (basisCoords u (x - p)).1 ∧ 0 < (basisCoords u (x - p)).2 ∧
        (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 < s}
  have hU_open : IsOpen U := by
    have hc : Continuous (fun x : Plane => basisCoords u (x - p)) :=
      (continuous_basisCoords u).comp (continuous_id.sub continuous_const)
    have h1 : IsOpen {x : Plane | 0 < (basisCoords u (x - p)).1} :=
      isOpen_lt continuous_const (continuous_fst.comp hc)
    have h2 : IsOpen {x : Plane | 0 < (basisCoords u (x - p)).2} :=
      isOpen_lt continuous_const (continuous_snd.comp hc)
    have h3 : IsOpen {x : Plane | (basisCoords u (x - p)).1 + (basisCoords u (x - p)).2 < s} :=
      isOpen_lt ((continuous_fst.comp hc).add (continuous_snd.comp hc)) continuous_const
    exact h1.inter (h2.inter h3)
  constructor
  · intro hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    set α := (basisCoords u (x - p)).1
    set β := (basisCoords u (x - p)).2
    have hx_mem : x ∈ {y : Plane | 0 ≤ (basisCoords u (y - p)).1 ∧ 0 ≤ (basisCoords u (y - p)).2 ∧
        (basisCoords u (y - p)).1 + (basisCoords u (y - p)).2 ≤ s} :=
      hball (Metric.mem_ball_self hε)
    have h1 : 0 < α := by
      by_contra hle; push_neg at hle
      have hα : α = 0 := le_antisymm hle hx_mem.1
      let y := x + (-(ε / 2)) • u
      have hy_dist : dist y x < ε := by
        have hsub : y - x = (-(ε / 2)) • u := by simp [y]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε), hu, mul_one]
        linarith
      have hy_mem := hball hy_dist
      have hy_sub : y - p = (x - p) + (-(ε / 2)) • u := by simp [y]; abel
      have hbc : basisCoords u (y - p) = (α - ε / 2, β) := by
        rw [hy_sub, basisCoords_add]
        have hu1 : (-(ε / 2)) • u = (-(ε / 2)) • u + (0 : ℝ) • R60 u := by simp
        rw [hu1, basisCoords_unique u hu]; ext <;> dsimp [α, β] <;> ring
      have hy1 : 0 ≤ (basisCoords u (y - p)).1 := hy_mem.1
      rw [hbc] at hy1; dsimp at hy1; linarith
    have h2 : 0 < β := by
      by_contra hle; push_neg at hle
      have hβ : β = 0 := le_antisymm hle hx_mem.2.1
      let y := x + (-(ε / 2)) • R60 u
      have hy_dist : dist y x < ε := by
        have hsub : y - x = (-(ε / 2)) • R60 u := by simp [y]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε), R60_norm, hu, mul_one]
        linarith
      have hy_mem := hball hy_dist
      have hy_sub : y - p = (x - p) + (-(ε / 2)) • R60 u := by simp [y]; abel
      have hbc : basisCoords u (y - p) = (α, β - ε / 2) := by
        rw [hy_sub, basisCoords_add]
        have hu1 : (-(ε / 2)) • R60 u = (0 : ℝ) • u + (-(ε / 2)) • R60 u := by simp
        rw [hu1, basisCoords_unique u hu]; ext <;> dsimp [α, β] <;> ring
      have hy2 : 0 ≤ (basisCoords u (y - p)).2 := hy_mem.2.1
      rw [hbc] at hy2; dsimp at hy2; linarith
    have h3 : α + β < s := by
      by_contra hge; push_neg at hge
      have hαβ : α + β = s := le_antisymm hx_mem.2.2 hge
      let y := x + (ε / 2) • u
      have hy_dist : dist y x < ε := by
        have hsub : y - x = (ε / 2) • u := by simp [y]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), hu, mul_one]
        linarith
      have hy_mem := hball hy_dist
      have hy_sub : y - p = (x - p) + (ε / 2) • u := by simp [y]; abel
      have hbc : basisCoords u (y - p) = (α + ε / 2, β) := by
        rw [hy_sub, basisCoords_add]
        have hu1 : (ε / 2) • u = (ε / 2) • u + (0 : ℝ) • R60 u := by simp
        rw [hu1, basisCoords_unique u hu]; ext <;> dsimp [α, β] <;> ring
      have hy3 : (basisCoords u (y - p)).1 + (basisCoords u (y - p)).2 ≤ s := hy_mem.2.2
      rw [hbc] at hy3; dsimp at hy3; linarith
    exact ⟨h1, h2, h3⟩
  · intro hx
    have hsub : U ⊆ {y : Plane | 0 ≤ (basisCoords u (y - p)).1 ∧ 0 ≤ (basisCoords u (y - p)).2 ∧
        (basisCoords u (y - p)).1 + (basisCoords u (y - p)).2 ≤ s} := by
      intro y ⟨h1, h2, h3⟩; exact ⟨h1.le, h2.le, h3.le⟩
    exact interior_maximal hsub hU_open hx

/-- Cyclically shifting the anchor vertex of an equilateral triangle rotates its frame by 120 deg. -/
lemma triangle_shift_vertex (p u : Plane) (s : ℝ) :
    convexHull ℝ {p, p + s • u, p + s • R60 u} =
      convexHull ℝ {p + s • u, (p + s • u) + s • R60 (R60 u),
        (p + s • u) + s • R60 (R60 (R60 u))} := by
  have h1 : (p + s • u) + s • R60 (R60 u) = p + s • R60 u := by
    rw [R60_sq, smul_sub]; abel
  have h2 : (p + s • u) + s • R60 (R60 (R60 u)) = p := by
    rw [R60_cube, smul_neg]; abel
  rw [h1, h2]
  congr 1; ext x; simp; tauto

def IsAligned (uS u : Plane) : Prop :=
  ∃ k : Fin 6, u = R60^[k.val] uS

lemma isAligned_R60 {uS u : Plane} (h : IsAligned uS u) : IsAligned uS (R60 u) := by
  obtain ⟨k, rfl⟩ := h
  refine ⟨⟨(k.val + 1) % 6, Nat.mod_lt _ (by omega)⟩, ?_⟩
  have hstep : R60 (R60^[k.val] uS) = R60^[k.val + 1] uS := (Function.iterate_succ_apply' R60 k.val uS).symm
  rw [hstep]
  fin_cases k <;> simp [R60_six]

lemma isAligned_R60Inv {uS u : Plane} (h : IsAligned uS u) : IsAligned uS (R60Inv u) := by
  have h5 := isAligned_R60 (isAligned_R60 (isAligned_R60 (isAligned_R60 (isAligned_R60 h))))
  have heq : R60 (R60 (R60 (R60 (R60 u)))) = R60Inv u := by
    have h6 := R60_six u
    have : R60 (R60 (R60 (R60 (R60 (R60 u))))) = u := h6
    have hinv := congrArg R60Inv this
    rwa [R60Inv_comp] at hinv
  rwa [heq] at h5

lemma isAligned_neg {uS u : Plane} (h : IsAligned uS u) : IsAligned uS (-u) := by
  have h3 := isAligned_R60 (isAligned_R60 (isAligned_R60 h))
  rwa [R60_cube] at h3

lemma isAligned_R60_iff {uS u : Plane} : IsAligned uS (R60 u) ↔ IsAligned uS u :=
  ⟨fun h => by simpa [R60Inv_comp] using isAligned_R60Inv h, isAligned_R60⟩

lemma isAligned_R60Inv_iff {uS u : Plane} : IsAligned uS (R60Inv u) ↔ IsAligned uS u :=
  ⟨fun h => by simpa [R60_comp_inv] using isAligned_R60 h, isAligned_R60Inv⟩

lemma scaled_hull_pos (pS uS p : Plane) (L s : ℝ) (hL : 0 < L) :
    convexHull ℝ {p, p + s • uS, p + s • R60 uS} =
      (fun x => (s / L) • x + (p - (s / L) • pS)) ''
        convexHull ℝ {pS, pS + L • uS, pS + L • R60 uS} := by
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane (s / L)).toAffineMap + AffineMap.const ℝ Plane (p - (s / L) • pS)
  have him := F.image_convexHull {pS, pS + L • uS, pS + L • R60 uS}
  simp only [Set.image_insert_eq, Set.image_singleton] at him
  change _ = F '' convexHull ℝ _
  rw [him]
  have hL0 : L ≠ 0 := hL.ne'
  have h0 : F pS = p := by simp [F]
  have h1 : F (pS + L • uS) = p + s • uS := by
    simp [F, smul_add, smul_smul, div_mul_cancel₀ s hL0]; abel
  have h2 : F (pS + L • R60 uS) = p + s • R60 uS := by
    simp [F, smul_add, smul_smul, div_mul_cancel₀ s hL0]; abel
  rw [h0, h1, h2]

lemma scaled_hull_neg (pS uS p : Plane) (L s : ℝ) (hL : 0 < L) :
    convexHull ℝ {p, p + s • (-uS), p + s • R60 (-uS)} =
      (fun x => (-(s : ℝ) / L) • x + (p + (s / L) • pS)) ''
        convexHull ℝ {pS, pS + L • uS, pS + L • R60 uS} := by
  let F : Plane →ᵃ[ℝ] Plane :=
    (LinearMap.lsmul ℝ Plane (-s / L)).toAffineMap + AffineMap.const ℝ Plane (p + (s / L) • pS)
  have him := F.image_convexHull {pS, pS + L • uS, pS + L • R60 uS}
  simp only [Set.image_insert_eq, Set.image_singleton] at him
  change _ = F '' convexHull ℝ _
  rw [him]
  have hL0 : L ≠ 0 := hL.ne'
  have h0 : F pS = p := by simp [F, neg_div, neg_smul]
  have h1 : F (pS + L • uS) = p + s • (-uS) := by
    simp [F, neg_div, smul_add, smul_smul, div_mul_cancel₀ s hL0]; abel
  have h2 : F (pS + L • R60 uS) = p + s • R60 (-uS) := by
    simp [F, neg_div, smul_add, smul_smul, div_mul_cancel₀ s hL0, map_neg]; abel
  rw [h0, h1, h2]

lemma aligned_gives_signed_scale {pS uS p u : Plane} {L : ℝ} {s : ℕ} (hL : 0 < L)
    (hal : IsAligned uS u) :
    ∃ (d : ℤ) (v : Plane), d.natAbs = s ∧
      convexHull ℝ {p, p + (s : ℝ) • u, p + (s : ℝ) • R60 u} =
        (fun x => ((d : ℝ) / L) • x + v) '' convexHull ℝ {pS, pS + L • uS, pS + L • R60 uS} := by
  obtain ⟨k, rfl⟩ := hal
  fin_cases k
  · refine ⟨(s : ℤ), p - ((s : ℝ) / L) • pS, Int.natAbs_natCast s, ?_⟩
    simpa using scaled_hull_pos pS uS p L (s : ℝ) hL
  · have hsh := triangle_shift_vertex p (R60 uS) (s : ℝ)
    have h3 : R60 (R60 (R60 uS)) = -uS := R60_cube uS
    refine ⟨-(s : ℤ), (p + (s : ℝ) • R60 uS) + ((s : ℝ) / L) • pS, by simp, ?_⟩
    change convexHull ℝ {p, p + (s : ℝ) • R60 uS, p + (s : ℝ) • R60 (R60 uS)} = _
    rw [hsh, h3]
    simpa using scaled_hull_neg pS uS (p + (s : ℝ) • R60 uS) L (s : ℝ) hL
  · have hsh1 := triangle_shift_vertex p (R60 (R60 uS)) (s : ℝ)
    have hsh2 := triangle_shift_vertex (p + (s : ℝ) • R60 (R60 uS)) (R60 (R60 (R60 (R60 uS)))) (s : ℝ)
    have h6 : R60 (R60 (R60 (R60 (R60 (R60 uS))))) = uS := R60_six uS
    set p' := (p + (s : ℝ) • R60 (R60 uS)) + (s : ℝ) • R60 (R60 (R60 (R60 uS)))
    refine ⟨(s : ℤ), p' - ((s : ℝ) / L) • pS, Int.natAbs_natCast s, ?_⟩
    change convexHull ℝ {p, p + (s : ℝ) • R60 (R60 uS), p + (s : ℝ) • R60 (R60 (R60 uS))} = _
    rw [hsh1, hsh2, h6]
    simpa [p'] using scaled_hull_pos pS uS p' L (s : ℝ) hL
  · have h3 : R60^[3] uS = -uS := R60_cube uS
    refine ⟨-(s : ℤ), p + ((s : ℝ) / L) • pS, by simp, ?_⟩
    dsimp only; rw [h3]
    simpa using scaled_hull_neg pS uS p L (s : ℝ) hL
  · have hsh := triangle_shift_vertex p (R60^[4] uS) (s : ℝ)
    have h6 : R60 (R60 (R60^[4] uS)) = uS := R60_six uS
    set p' := p + (s : ℝ) • R60^[4] uS
    refine ⟨(s : ℤ), p' - ((s : ℝ) / L) • pS, Int.natAbs_natCast s, ?_⟩
    dsimp only; rw [hsh, h6]
    exact (scaled_hull_pos pS uS p' L (s : ℝ) hL).trans (by simp [p'])
  · have hsh1 := triangle_shift_vertex p (R60^[5] uS) (s : ℝ)
    have hsh2 := triangle_shift_vertex (p + (s : ℝ) • R60^[5] uS) (R60 (R60 (R60^[5] uS))) (s : ℝ)
    have h9 : R60 (R60 (R60 (R60 (R60^[5] uS)))) = -uS := by
      change R60 (R60 (R60 (R60^[6] uS))) = -uS
      rw [R60_six, R60_cube]
    set p' := (p + (s : ℝ) • R60^[5] uS) + (s : ℝ) • R60 (R60 (R60^[5] uS))
    refine ⟨-(s : ℤ), p' + ((s : ℝ) / L) • pS, by simp, ?_⟩
    dsimp only; rw [hsh1, hsh2, h9]
    have hsc := scaled_hull_neg pS uS p' L (s : ℝ) hL
    have hcast : ((-(s : ℤ) : ℤ) : ℝ) = -(s : ℝ) := by push_cast; ring
    rw [hcast]; exact hsc

lemma unaligned_basisCoords_nonzero {uS u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hal : IsAligned uS u) (hun : ¬ IsAligned uS w) :
    (basisCoords u w).1 ≠ 0 ∧ (basisCoords u w).2 ≠ 0 ∧
      (basisCoords u w).1 + (basisCoords u w).2 ≠ 0 := by
  set a := (basisCoords u w).1
  set b := (basisCoords u w).2
  have hrep : w = a • u + b • R60 u := basisCoords_eq u w hu
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    have hw' : w = b • R60 u := by rw [hrep, ha, zero_smul, zero_add]
    have hb : |b| = 1 := by
      have := congrArg norm hw'; rw [hw, norm_smul, Real.norm_eq_abs, R60_norm, hu, mul_one] at this
      exact this.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hb with hb1 | hb1
    · exact hun (by simpa [hw', hb1] using isAligned_R60 hal)
    · exact hun (by simpa [hw', hb1] using isAligned_neg (isAligned_R60 hal))
  · intro hb
    have hw' : w = a • u := by rw [hrep, hb, zero_smul, add_zero]
    have ha : |a| = 1 := by
      have := congrArg norm hw'; rw [hw, norm_smul, Real.norm_eq_abs, hu, mul_one] at this
      exact this.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha with ha1 | ha1
    · exact hun (by simpa [hw', ha1] using hal)
    · exact hun (by simpa [hw', ha1] using isAligned_neg hal)
  · intro hab
    have hb : b = -a := by linarith
    have hw' : w = a • R60Inv u := by
      rw [hrep, hb, neg_smul]; change a • u + -(a • R60 u) = a • (u - R60 u); rw [smul_sub]; abel
    have ha : |a| = 1 := by
      have := congrArg norm hw'; rw [hw, norm_smul, Real.norm_eq_abs, R60Inv_norm, hu, mul_one] at this
      exact this.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha with ha1 | ha1
    · exact hun (by simpa [hw', ha1] using isAligned_R60Inv hal)
    · exact hun (by simpa [hw', ha1] using isAligned_neg (isAligned_R60Inv hal))

/-- Dichotomy for an unaligned ray w starting at a point x in an aligned triangle T. -/
lemma aligned_ray_dichotomy {uS p u w x : Plane} {s : ℝ}
    (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hs : 0 < s)
    (hal : IsAligned uS u) (hun : ¬ IsAligned uS w)
    (hx : x ∈ convexHull ℝ {p, p + s • u, p + s • R60 u}) :
    (∃ δ > 0, ∀ w' : Plane, ‖w' - w‖ < δ → ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        x + t • w' ∈ interior (convexHull ℝ {p, p + s • u, p + s • R60 u})) ∨
    (∃ δ > 0, ∀ w' : Plane, ‖w' - w‖ < δ → ∀ t : ℝ, 0 < t →
        x + t • w' ∉ convexHull ℝ {p, p + s • u, p + s • R60 u}) := by
  have hx' := hx
  rw [hull_eq_coords p u hu s hs] at hx'
  obtain ⟨hα0, hβ0, hαβs⟩ := hx'
  set α := (basisCoords u (x - p)).1
  set β := (basisCoords u (x - p)).2
  set a := (basisCoords u w).1
  set b := (basisCoords u w).2
  obtain ⟨ha0, hb0, hab0⟩ := unaligned_basisCoords_nonzero hu hw hal hun
  have hc1 : Continuous (fun z : Plane => (basisCoords u z).1) := continuous_fst.comp (continuous_basisCoords u)
  have hc2 : Continuous (fun z : Plane => (basisCoords u z).2) := continuous_snd.comp (continuous_basisCoords u)
  have hc12 : Continuous (fun z : Plane => (basisCoords u z).1 + (basisCoords u z).2) := hc1.add hc2
  by_cases hbad : (α = 0 ∧ a < 0) ∨ (β = 0 ∧ b < 0) ∨ (α + β = s ∧ 0 < a + b)
  · right
    rcases hbad with ⟨hα, ha⟩ | ⟨hβ, hb⟩ | ⟨hαβ, hab⟩
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc1.continuousAt (-a / 2) (by linarith)
      refine ⟨δ, hδ, fun w' hw' t ht hmem => ?_⟩
      rw [hull_eq_coords p u hu s hs] at hmem
      have hsub : x + t • w' - p = (x - p) + t • w' := by abel
      have h1 := hmem.1; rw [hsub, basisCoords_add, basisCoords_smul] at h1
      have hdist : dist ((basisCoords u w').1) a < -a / 2 := hball (by rwa [dist_eq_norm])
      rw [Real.dist_eq, abs_lt] at hdist
      have ha' : (basisCoords u w').1 < 0 := by linarith
      nlinarith
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc2.continuousAt (-b / 2) (by linarith)
      refine ⟨δ, hδ, fun w' hw' t ht hmem => ?_⟩
      rw [hull_eq_coords p u hu s hs] at hmem
      have hsub : x + t • w' - p = (x - p) + t • w' := by abel
      have h2 := hmem.2.1; rw [hsub, basisCoords_add, basisCoords_smul] at h2
      have hdist : dist ((basisCoords u w').2) b < -b / 2 := hball (by rwa [dist_eq_norm])
      rw [Real.dist_eq, abs_lt] at hdist
      have hb' : (basisCoords u w').2 < 0 := by linarith
      nlinarith
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc12.continuousAt ((a + b) / 2) (by linarith)
      refine ⟨δ, hδ, fun w' hw' t ht hmem => ?_⟩
      rw [hull_eq_coords p u hu s hs] at hmem
      have hsub : x + t • w' - p = (x - p) + t • w' := by abel
      have h3 := hmem.2.2; rw [hsub, basisCoords_add, basisCoords_smul] at h3
      have hdist : dist ((basisCoords u w').1 + (basisCoords u w').2) (a + b) < (a + b) / 2 :=
        hball (by rwa [dist_eq_norm])
      rw [Real.dist_eq, abs_lt] at hdist
      have hab' : 0 < (basisCoords u w').1 + (basisCoords u w').2 := by linarith
      nlinarith
  · left
    push_neg at hbad
    obtain ⟨hbad1, hbad2, hbad3⟩ := hbad
    have hα_good : 0 < α ∨ 0 < a := by
      rcases eq_or_lt_of_le hα0 with h | h
      · right; exact lt_of_le_of_ne (hbad1 h.symm) ha0.symm
      · left; exact h
    have hβ_good : 0 < β ∨ 0 < b := by
      rcases eq_or_lt_of_le hβ0 with h | h
      · right; exact lt_of_le_of_ne (hbad2 h.symm) hb0.symm
      · left; exact h
    have hαβ_good : α + β < s ∨ a + b < 0 := by
      rcases eq_or_lt_of_le hαβs with h | h
      · right; exact lt_of_le_of_ne (hbad3 h) hab0
      · left; exact h
    -- Bound |a'|, |b'|, |a'+b'| and keep signs near w
    obtain ⟨δ1, hδ1, hb1⟩ := Metric.continuousAt_iff.mp hc1.continuousAt (|a| / 2) (by positivity)
    obtain ⟨δ2, hδ2, hb2⟩ := Metric.continuousAt_iff.mp hc2.continuousAt (|b| / 2) (by positivity)
    obtain ⟨δ3, hδ3, hb3⟩ := Metric.continuousAt_iff.mp hc12.continuousAt (|a + b| / 2) (by positivity)
    set M := max (|a| * 2) (max (|b| * 2) (|a + b| * 2)) + 1
    have hM : 0 < M := by positivity
    let δα : ℝ := if 0 < α then α / M else 1
    let δβ : ℝ := if 0 < β then β / M else 1
    let δs : ℝ := if α + β < s then (s - (α + β)) / M else 1
    have hδα : 0 < δα := by dsimp [δα]; split_ifs with h <;> positivity
    have hδβ : 0 < δβ := by dsimp [δβ]; split_ifs with h <;> positivity
    have hδs : 0 < δs := by
      dsimp [δs]; split_ifs with h
      · exact div_pos (by linarith) hM
      · norm_num
    set δ := min (min δ1 (min δ2 δ3)) (min δα (min δβ δs))
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, fun w' hw' t ht => ?_⟩
    rw [mem_interior_hull_iff p u hu s hs]
    have hsub : x + t • w' - p = (x - p) + t • w' := by abel
    rw [hsub, basisCoords_add, basisCoords_smul]
    have hd1 : dist ((basisCoords u w').1) a < |a| / 2 :=
      hb1 (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw' (le_trans (min_le_left _ _) (min_le_left _ _)))
    have hd2 : dist ((basisCoords u w').2) b < |b| / 2 :=
      hb2 (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw' (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    have hd3 : dist ((basisCoords u w').1 + (basisCoords u w').2) (a + b) < |a + b| / 2 :=
      hb3 (by rw [dist_eq_norm]; exact lt_of_lt_of_le hw' (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _))))
    rw [Real.dist_eq, abs_lt] at hd1 hd2 hd3
    have ht0 : 0 < t := ht.1
    have hta : t < δα := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (min_le_left _ _))
    have htb : t < δβ := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hts : t < δs := lt_of_lt_of_le ht.2 (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have ha_bound : |(basisCoords u w').1| ≤ M := by
      have h1 : |a| * 2 ≤ M := by dsimp [M]; linarith [le_max_left (|a| * 2) (max (|b| * 2) (|a + b| * 2))]
      rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a]
    have hb_bound : |(basisCoords u w').2| ≤ M := by
      have h1 : |b| * 2 ≤ M := by
        dsimp [M]
        linarith [le_trans (le_max_left (|b| * 2) (|a + b| * 2)) (le_max_right (|a| * 2) _)]
      rw [abs_le]; constructor <;> linarith [neg_abs_le b, le_abs_self b]
    have hab_bound : |(basisCoords u w').1 + (basisCoords u w').2| ≤ M := by
      have h1 : |a + b| * 2 ≤ M := by
        dsimp [M]
        linarith [le_trans (le_max_right (|b| * 2) (|a + b| * 2)) (le_max_right (|a| * 2) _)]
      rw [abs_le]; constructor <;> linarith [neg_abs_le (a + b), le_abs_self (a + b)]
    refine ⟨?_, ?_, ?_⟩
    · rcases hα_good with hαp | hap
      · simp only [δα, if_pos hαp] at hta
        have htm : t * M < α := (lt_div_iff₀ hM).mp hta
        have := (abs_le.mp ha_bound).1
        nlinarith
      · have : 0 < (basisCoords u w').1 := by rw [abs_of_pos hap] at hd1; linarith
        nlinarith
    · rcases hβ_good with hβp | hbp
      · simp only [δβ, if_pos hβp] at htb
        have htm : t * M < β := (lt_div_iff₀ hM).mp htb
        have := (abs_le.mp hb_bound).1
        nlinarith
      · have : 0 < (basisCoords u w').2 := by rw [abs_of_pos hbp] at hd2; linarith
        nlinarith
    · rcases hαβ_good with hsp | habn
      · simp only [δs, if_pos hsp] at hts
        have htm : t * M < s - (α + β) := (lt_div_iff₀ hM).mp hts
        have := (abs_le.mp hab_bound).2
        nlinarith
      · have : (basisCoords u w').1 + (basisCoords u w').2 < 0 := by
          rw [abs_of_neg habn] at hd3; linarith
        nlinarith

/-- Pick a vector v not orthogonal to any vector in a finite family of nonzero vectors. -/
lemma pick_generic_vector {m : ℕ} (e : Fin m → Plane) (he : ∀ k, e k ≠ 0) :
    ∃ v : Plane, ∀ k : Fin m, @inner ℝ Plane _ v (e k) ≠ 0 := by
  let vq (q : ℕ) : Plane := WithLp.toLp 2 ![1, (q : ℝ)]
  -- For each k, at most one q satisfies inner (vq q) (e k) = 0
  have huniq : ∀ k : Fin m, ∀ q₁ q₂ : ℕ,
      @inner ℝ Plane _ (vq q₁) (e k) = 0 → @inner ℝ Plane _ (vq q₂) (e k) = 0 → q₁ = q₂ := by
    intro k q₁ q₂ h1 h2
    rw [inner_plane] at h1 h2
    simp only [vq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_mul] at h1 h2
    by_contra hne
    have hne' : (q₁ : ℝ) ≠ (q₂ : ℝ) := by exact_mod_cast hne
    have he1 : e k 1 = 0 := by
      have : ((q₁ : ℝ) - (q₂ : ℝ)) * e k 1 = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne')
    have he0 : e k 0 = 0 := by rw [he1, mul_zero, add_zero] at h1; exact h1
    apply he k
    ext i; fin_cases i <;> assumption
  let bad : Finset ℕ := (Finset.range (m + 1)).filter (fun q => ∃ k : Fin m, @inner ℝ Plane _ (vq q) (e k) = 0)
  have hcard : bad.card ≤ m := by
    have hsub : bad ⊆ Finset.univ.biUnion (fun k : Fin m =>
        (Finset.range (m + 1)).filter (fun q => @inner ℝ Plane _ (vq q) (e k) = 0)) := by
      intro q hq
      simp only [bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq ⊢
      obtain ⟨hqr, k, hk⟩ := hq
      exact ⟨k, hqr, hk⟩
    calc bad.card
        ≤ (Finset.univ.biUnion (fun k : Fin m =>
            (Finset.range (m + 1)).filter (fun q => @inner ℝ Plane _ (vq q) (e k) = 0))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ k : Fin m, ((Finset.range (m + 1)).filter (fun q => @inner ℝ Plane _ (vq q) (e k) = 0)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _k : Fin m, 1 := by
          apply Finset.sum_le_sum
          intro k _
          exact Finset.card_le_one.mpr (fun q₁ h1 q₂ h2 =>
            huniq k q₁ q₂ (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2)
      _ = m := by simp
  have hlt : bad.card < (Finset.range (m + 1)).card := by rw [Finset.card_range]; omega
  obtain ⟨q, hq_mem, hq_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨vq q, fun k hk => hq_not ?_⟩
  exact Finset.mem_filter.mpr ⟨hq_mem, k, hk⟩

/-- If x maximizes inner v · on a triangle T and v is not orthogonal to any edge of T,
    then x must be a vertex of T, so T has a frame anchored at x. -/
lemma maximizer_is_vertex {p u v x : Plane} {s : ℝ} (hu : ‖u‖ = 1) (hs : 0 < s)
    (hx : x ∈ convexHull ℝ {p, p + s • u, p + s • R60 u})
    (hmax : ∀ y ∈ convexHull ℝ {p, p + s • u, p + s • R60 u}, @inner ℝ Plane _ v y ≤ @inner ℝ Plane _ v x)
    (hv1 : @inner ℝ Plane _ v u ≠ 0)
    (hv2 : @inner ℝ Plane _ v (R60 u) ≠ 0)
    (hv3 : @inner ℝ Plane _ v (R60 (R60 u)) ≠ 0) :
    ∃ w : Plane, ‖w‖ = 1 ∧ (w = u ∨ w = R60 (R60 u) ∨ w = R60 (R60 (R60 (R60 u)))) ∧
      convexHull ℝ {p, p + s • u, p + s • R60 u} = convexHull ℝ {x, x + s • w, x + s • R60 w} := by
  have hx' := hx
  rw [hull_eq_coords p u hu s hs] at hx'
  obtain ⟨hα0, hβ0, hαβs⟩ := hx'
  set α := (basisCoords u (x - p)).1
  set β := (basisCoords u (x - p)).2
  have hx_eq : x = p + α • u + β • R60 u := by
    have := basisCoords_eq u (x - p) hu
    calc x = p + (x - p) := by abel
    _ = p + (α • u + β • R60 u) := by rw [← this]
    _ = p + α • u + β • R60 u := by abel
  have hvp : @inner ℝ Plane _ v p ≤ @inner ℝ Plane _ v x := hmax p (subset_convexHull ℝ _ (by simp))
  have hvq : @inner ℝ Plane _ v (p + s • u) ≤ @inner ℝ Plane _ v x := hmax _ (subset_convexHull ℝ _ (by simp))
  have hvr : @inner ℝ Plane _ v (p + s • R60 u) ≤ @inner ℝ Plane _ v x := hmax _ (subset_convexHull ℝ _ (by simp))
  have hlin : @inner ℝ Plane _ v x = @inner ℝ Plane _ v p + α * @inner ℝ Plane _ v u + β * @inner ℝ Plane _ v (R60 u) := by
    rw [hx_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  have hlinq : @inner ℝ Plane _ v (p + s • u) = @inner ℝ Plane _ v p + s * @inner ℝ Plane _ v u := by
    rw [inner_add_right, inner_smul_right]
  have hlinr : @inner ℝ Plane _ v (p + s • R60 u) = @inner ℝ Plane _ v p + s * @inner ℝ Plane _ v (R60 u) := by
    rw [inner_add_right, inner_smul_right]
  have h3' : @inner ℝ Plane _ v (R60 u) ≠ @inner ℝ Plane _ v u := by
    intro heq; apply hv3; rw [R60_sq, inner_sub_right, heq, sub_self]
  -- Now compare the 3 vertex values: inner v p, inner v p + s * inner v u, inner v p + s * inner v (R60 u)
  -- They are pairwise distinct!
  by_cases h1 : @inner ℝ Plane _ v u < 0 ∧ @inner ℝ Plane _ v (R60 u) < 0
  · have hα : α = 0 := by nlinarith
    have hβ : β = 0 := by nlinarith
    have hxp : x = p := by rw [hx_eq, hα, hβ]; simp
    exact ⟨u, hu, Or.inl rfl, by rw [hxp]⟩
  · by_cases h2 : 0 < @inner ℝ Plane _ v u ∧ @inner ℝ Plane _ v (R60 u) < @inner ℝ Plane _ v u
    · have hβ : β = 0 := by nlinarith
      have hα : α = s := by nlinarith
      have hxq : x = p + s • u := by rw [hx_eq, hα, hβ]; simp
      refine ⟨R60 (R60 u), by rw [R60_norm, R60_norm, hu], Or.inr (Or.inl rfl), ?_⟩
      rw [hxq]; exact triangle_shift_vertex p u s
    · have h3 : 0 < @inner ℝ Plane _ v (R60 u) ∧ @inner ℝ Plane _ v u < @inner ℝ Plane _ v (R60 u) := by
        rcases lt_or_gt_of_ne hv1 with ha | ha <;> rcases lt_or_gt_of_ne hv2 with hb | hb <;>
          rcases lt_or_gt_of_ne h3' with hc | hc <;> first | exact ⟨hb, hc⟩ | (exfalso; exact h1 ⟨ha, hb⟩) | (exfalso; exact h2 ⟨ha, hc⟩) | linarith
      have hα : α = 0 := by nlinarith
      have hβ : β = s := by nlinarith
      have hxr : x = p + s • R60 u := by rw [hx_eq, hα, hβ]; simp
      have hsh1 := triangle_shift_vertex p u s
      have hsh2 := triangle_shift_vertex (p + s • u) (R60 (R60 u)) s
      have hxr' : (p + s • u) + s • R60 (R60 u) = x := by rw [hxr, R60_sq, smul_sub]; abel
      refine ⟨R60 (R60 (R60 (R60 u))), by simp [R60_norm, hu], Or.inr (Or.inr rfl), ?_⟩
      rw [hsh1, hsh2, hxr']

/-- Complete geometric alignment theorem (R2.H1): every tile in a dissection of an equilateral
    triangle S into equilateral triangles is a translate of a signed scalar multiple of S. -/
theorem geometric_alignment :
    ∀ (n : ℕ) (L : ℝ) (S : Set Plane) (s : Fin n → ℕ) (T : Fin n → Set Plane),
      IsEquilateralTriangle L S → (∀ i, IsEquilateralTriangle (s i : ℝ) (T i)) →
      (⋃ i, T i) = S → (∀ i j, i ≠ j → Disjoint (interior (T i)) (interior (T j))) →
      ∀ i, ∃ (d : ℤ) (v : Plane), d.natAbs = s i ∧ T i = (fun x => ((d : ℝ) / L) • x + v) '' S := by
  intro n L S s T hS hT hcover hdisj
  obtain ⟨pS, uS, huS, hS_eq⟩ := equilateral_oriented hS
  have hL : 0 < L := hS.1
  -- Extract oriented frames for all tiles
  choose p u hu hT_eq using fun i => equilateral_oriented (hT i)
  have hs_pos : ∀ i, (0 : ℝ) < (s i : ℝ) := fun i => (hT i).1
  -- Suffices to show every tile is aligned
  suffices hall : ∀ i : Fin n, IsAligned uS (u i) by
    intro i
    obtain ⟨d, v, hd, hEq⟩ := aligned_gives_signed_scale (pS := pS) (p := p i) hL (hall i)
    exact ⟨d, v, hd, by rw [hT_eq i, hS_eq, hEq]⟩
  by_contra hnot
  push_neg at hnot
  -- B is the nonempty finset of unaligned tiles
  classical
  let B : Finset (Fin n) := Finset.univ.filter (fun i => ¬ IsAligned uS (u i))
  have hB_ne : B.Nonempty := by
    obtain ⟨i0, hi0⟩ := hnot
    exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ i0, hi0⟩⟩
  -- Pick generic direction v not orthogonal to any edge of any tile (3*n edges)
  let edgeVec (k : Fin (3 * n)) : Plane :=
    let i : Fin n := ⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    match k.val % 3 with
    | 0 => u i
    | 1 => R60 (u i)
    | _ => R60 (R60 (u i))
  have hedge_ne : ∀ k : Fin (3 * n), edgeVec k ≠ 0 := by
    intro k
    dsimp only [edgeVec]
    set i : Fin n := ⟨k.val / 3, Nat.div_lt_of_lt_mul (by omega)⟩
    have hu1 : ‖u i‖ = 1 := hu i
    split <;> intro h0
    · rw [h0, norm_zero] at hu1; norm_num at hu1
    · have := R60_norm (u i); rw [h0, norm_zero, hu1] at this; norm_num at this
    · have := R60_norm (R60 (u i)); rw [h0, norm_zero, R60_norm, hu1] at this; norm_num at this
  obtain ⟨v, hv⟩ := pick_generic_vector edgeVec hedge_ne
  have hv_edges : ∀ i : Fin n,
      @inner ℝ Plane _ v (u i) ≠ 0 ∧
      @inner ℝ Plane _ v (R60 (u i)) ≠ 0 ∧
      @inner ℝ Plane _ v (R60 (R60 (u i))) ≠ 0 := by
    intro i
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hv ⟨3 * i.val, by omega⟩
      dsimp only [edgeVec] at h0
      have hdiv : (3 * i.val) / 3 = i.val := by omega
      have hmod : (3 * i.val) % 3 = 0 := by omega
      simpa [hdiv, hmod] using h0
    · have h1 := hv ⟨3 * i.val + 1, by omega⟩
      dsimp only [edgeVec] at h1
      have hdiv : (3 * i.val + 1) / 3 = i.val := by omega
      have hmod : (3 * i.val + 1) % 3 = 1 := by omega
      simpa [hdiv, hmod] using h1
    · have h2 := hv ⟨3 * i.val + 2, by omega⟩
      dsimp only [edgeVec] at h2
      have hdiv : (3 * i.val + 2) / 3 = i.val := by omega
      have hmod : (3 * i.val + 2) % 3 = 2 := by omega
      simpa [hdiv, hmod] using h2
  -- Maximize inner v · on K = ⋃ i ∈ B, T i
  let K : Set Plane := ⋃ i ∈ B, T i
  have hT_compact : ∀ i : Fin n, IsCompact (T i) := fun i => by
    rw [hT_eq i]
    exact Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.toFinite _)
  have hK_compact : IsCompact K := B.isCompact_biUnion (fun i _ => hT_compact i)
  have hK_ne : K.Nonempty := by
    obtain ⟨i0, hi0⟩ := hB_ne
    refine ⟨p i0, Set.mem_biUnion hi0 ?_⟩
    rw [hT_eq i0]; exact subset_convexHull ℝ _ (by simp)
  have hcont : ContinuousOn (fun x : Plane => @inner ℝ Plane _ v x) K :=
    (innerSL ℝ v).continuous.continuousOn
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ := hK_compact.exists_isMaxOn hK_ne hcont
  have hxStar_le : ∀ i ∈ B, ∀ y ∈ T i, @inner ℝ Plane _ v y ≤ @inner ℝ Plane _ v xStar :=
    fun i hi y hy => hxStar_max (Set.mem_biUnion hi hy)
  -- Key step: given i ∈ B with cone [w, R60 w] at xStar, find j ∈ B with cone [R60Inv w, w] at xStar!
  have hstep : ∀ (i : Fin n), i ∈ B → ∀ (w : Plane), ‖w‖ = 1 → ¬ IsAligned uS w →
      T i = convexHull ℝ {xStar, xStar + (s i : ℝ) • w, xStar + (s i : ℝ) • R60 w} →
      ∃ j ∈ B, T j = convexHull ℝ {xStar, xStar + (s j : ℝ) • R60Inv w, xStar + (s j : ℝ) • w} := by
    intro i hi w hw hun hTi
    -- 1. S contains a neighborhood of ray w at xStar
    have hxStar_S : xStar ∈ S := by
      rw [← hcover]; exact Set.mem_iUnion.mpr ⟨i, by rw [hTi]; exact subset_convexHull ℝ _ (by simp)⟩
    have hS_in : ∃ δS > 0, ∀ w' : Plane, ‖w' - w‖ < δS → ∀ t ∈ Set.Ioo (0 : ℝ) δS, xStar + t • w' ∈ S := by
      rw [hS_eq] at hxStar_S ⊢
      rcases aligned_ray_dichotomy huS hw hL ⟨0, rfl⟩ hun hxStar_S with ⟨δ, hδ, h⟩ | ⟨δ, hδ, h⟩
      · exact ⟨δ, hδ, fun w' hw' t ht => interior_subset (h w' hw' t ht)⟩
      · -- Contradiction: T i ⊆ S contains points xStar + t • (w + ε • R60 w)
        exfalso
        set ε := min (δ / 2) (1 / 2)
        have hε : 0 < ε := by positivity
        set w' := w + ε • R60 w
        have hw'_dist : ‖w' - w‖ < δ := by
          have : w' - w = ε • R60 w := by simp [w']
          rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε, R60_norm, hw, mul_one]
          linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]
        set t := (s i : ℝ) / (2 * (1 + ε))
        have ht : 0 < t := div_pos (hs_pos i) (by linarith)
        have hmem_Ti : xStar + t • w' ∈ T i := by
          rw [hTi, hull_eq_coords xStar w hw (s i : ℝ) (hs_pos i)]
          simp only [Set.mem_setOf_eq]
          have hsub : xStar + t • w' - xStar = t • w + (t * ε) • R60 w := by
            simp only [w', smul_add, smul_smul]; abel
          rw [hsub, basisCoords_unique w hw]
          refine ⟨ht.le, (mul_pos ht hε).le, ?_⟩
          have hsum : t + t * ε = (s i : ℝ) / 2 := by
            dsimp [t]; field_simp [show (1 + ε) ≠ 0 by linarith]
          linarith [hs_pos i]
        have hmem_S : xStar + t • w' ∈ convexHull ℝ {pS, pS + L • uS, pS + L • R60 uS} := by
          rw [← hS_eq, ← hcover]; exact Set.mem_iUnion.mpr ⟨i, hmem_Ti⟩
        exact h w' hw'_dist t ht hmem_S
    obtain ⟨δS, hδS, hS_cov⟩ := hS_in
    -- 2. For every tile k that is either aligned OR does not contain xStar, it avoids a cone around w
    have havoid : ∀ k : Fin n, (IsAligned uS (u k) ∨ xStar ∉ T k) →
        ∃ δ > 0, ∀ w' : Plane, ‖w' - w‖ < δ → ∀ t ∈ Set.Ioo (0 : ℝ) δ, xStar + t • w' ∉ T k := by
      intro k hk
      by_cases hx_k : xStar ∈ T k
      · have hal_k : IsAligned uS (u k) := hk.resolve_right (not_not.mpr hx_k)
        have hx_k' := hx_k; rw [hT_eq k] at hx_k'
        rcases aligned_ray_dichotomy (hu k) hw (hs_pos k) hal_k hun hx_k' with ⟨δ, hδ, h⟩ | ⟨δ, hδ, h⟩
        · -- Contradiction with disjoint interiors of T i and T k!
          exfalso
          set ε := min (δ / 2) (1 / 2)
          have hε : 0 < ε := by positivity
          set w' := w + ε • R60 w
          have hw'_dist : ‖w' - w‖ < δ := by
            have : w' - w = ε • R60 w := by simp [w']
            rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε, R60_norm, hw, mul_one]
            linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]
          set t := min (δ / 2) ((s i : ℝ) / (2 * (1 + ε)))
          have ht : 0 < t := lt_min (half_pos hδ) (div_pos (hs_pos i) (by linarith))
          have ht_lt : t < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
          have hmem_k : xStar + t • w' ∈ interior (T k) := by rw [hT_eq k]; exact h w' hw'_dist t ⟨ht, ht_lt⟩
          have hmem_i : xStar + t • w' ∈ interior (T i) := by
            rw [hTi, mem_interior_hull_iff xStar w hw (s i : ℝ) (hs_pos i)]
            have hsub : xStar + t • w' - xStar = t • w + (t * ε) • R60 w := by
              simp only [w', smul_add, smul_smul]; abel
            rw [hsub, basisCoords_unique w hw]
            have ht2 : t * (1 + ε) ≤ (s i : ℝ) / 2 := by
              have := min_le_right (δ / 2) ((s i : ℝ) / (2 * (1 + ε)))
              have h1e : 0 < 1 + ε := by linarith
              calc t * (1 + ε) ≤ ((s i : ℝ) / (2 * (1 + ε))) * (1 + ε) :=
                    mul_le_mul_of_nonneg_right this h1e.le
                _ = (s i : ℝ) / 2 := by field_simp [h1e.ne']
            exact ⟨ht, mul_pos ht hε, by linarith [hs_pos i]⟩
          have hne_ik : i ≠ k := fun heq => (Finset.mem_filter.mp hi).2 (heq ▸ hal_k)
          exact Set.disjoint_left.mp (hdisj i k hne_ik) hmem_i hmem_k
        · exact ⟨δ, hδ, fun w' hw' t ht => by rw [hT_eq k]; exact h w' hw' t ht.1⟩
      · -- xStar ∉ T k, and T k is closed (compact), so open ball around xStar avoids T k
        have hopen : IsOpen (T k)ᶜ := (hT_compact k).isClosed.isOpen_compl
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen xStar hx_k
        set δ := min (1 : ℝ) (r / 3)
        refine ⟨δ, by positivity, fun w' hw' t ht hmem => ?_⟩
        have hw'_norm : ‖w'‖ ≤ 2 := by
          have : ‖w'‖ ≤ ‖w' - w‖ + ‖w‖ := by simpa using norm_add_le (w' - w) w
          have hδ1 : δ ≤ 1 := min_le_left _ _
          linarith
        have hdist : dist (xStar + t • w') xStar < r := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
          have htδ : t < r / 3 := lt_of_lt_of_le ht.2 (min_le_right _ _)
          nlinarith [norm_nonneg w']
        exact hball hdist hmem
    -- Take minimum δ over S and all avoid-tiles
    let Avoid : Finset (Fin n) := Finset.univ.filter (fun k => IsAligned uS (u k) ∨ xStar ∉ T k)
    choose δk hδk_pos hδk_avoid using fun k : {k : Fin n // k ∈ Avoid} =>
      havoid k.1 (Finset.mem_filter.mp k.2).2
    let δAll : ℝ := Finset.univ.fold min δS (fun k : {k : Fin n // k ∈ Avoid} => δk k)
    have hδAll_pos : 0 < δAll := by
      -- Prove inductively via Finset.fold
      have hmem : ∀ (A : Finset {k : Fin n // k ∈ Avoid}),
          0 < A.fold min δS (fun k => δk k) := by
        intro A
        refine Finset.induction_on A (by simpa using hδS) ?_
        intro a A' _ ih
        rw [Finset.fold_insert_idem]
        exact lt_min (hδk_pos a) ih
      exact hmem Finset.univ
    have hδAll_le_S : δAll ≤ δS := by
      have hmem : ∀ (A : Finset {k : Fin n // k ∈ Avoid}), A.fold min δS (fun k => δk k) ≤ δS := by
        intro A; refine Finset.induction_on A le_rfl ?_
        intro a A' _ ih; rw [Finset.fold_insert_idem]; exact le_trans (min_le_right _ _) ih
      exact hmem Finset.univ
    have hδAll_le_k : ∀ k : {k : Fin n // k ∈ Avoid}, δAll ≤ δk k := by
      intro k
      have hmem : ∀ (A : Finset {k : Fin n // k ∈ Avoid}), k ∈ A → A.fold min δS (fun j => δk j) ≤ δk k := by
        intro A
        refine Finset.induction_on A (fun hkA => by simp at hkA) ?_
        intro a A' _ ih hkA
        rw [Finset.fold_insert_idem]
        rcases Finset.mem_insert.mp hkA with rfl | hA'
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (ih hA')
      exact hmem Finset.univ (Finset.mem_univ k)
    -- Sequence of clockwise probes q_m = xStar + t_m • (w - ε_m • R60 w)
    let εm (m : ℕ) : ℝ := δAll / (2 * (m + 1 : ℝ))
    let tm (m : ℕ) : ℝ := δAll / 2
    let wm (m : ℕ) : Plane := w - εm m • R60 w
    let qm (m : ℕ) : Plane := xStar + tm m • wm m
    -- For every m, qm m ∈ S and avoids every k ∈ Avoid, so qm m ∈ T j for some j ∈ B with xStar ∈ T j!
    have hqm_cov : ∀ m : ℕ, ∃ j : Fin n, j ∈ B ∧ xStar ∈ T j ∧ qm m ∈ T j := by
      intro m
      have hεm_pos : 0 < εm m := div_pos hδAll_pos (by positivity)
      have hwm_dist : ‖wm m - w‖ < δAll := by
        have : wm m - w = -(εm m • R60 w) := by simp [wm]
        rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hεm_pos, R60_norm, hw, mul_one]
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
        have : δAll / (2 * (m + 1 : ℝ)) ≤ δAll / 2 :=
          div_le_div_of_nonneg_left hδAll_pos.le (by norm_num) (by linarith)
        linarith
      have htm_mem : tm m ∈ Set.Ioo (0 : ℝ) δAll := ⟨half_pos hδAll_pos, half_lt_self hδAll_pos⟩
      have hqm_S : qm m ∈ S := hS_cov (wm m) (lt_of_lt_of_le hwm_dist hδAll_le_S) (tm m)
        ⟨htm_mem.1, lt_of_lt_of_le htm_mem.2 hδAll_le_S⟩
      rw [← hcover] at hqm_S
      obtain ⟨j, hj_mem⟩ := Set.mem_iUnion.mp hqm_S
      by_cases hj_av : j ∈ Avoid
      · exfalso
        exact hδk_avoid ⟨j, hj_av⟩ (wm m) (lt_of_lt_of_le hwm_dist (hδAll_le_k ⟨j, hj_av⟩)) (tm m)
          ⟨htm_mem.1, lt_of_lt_of_le htm_mem.2 (hδAll_le_k ⟨j, hj_av⟩)⟩ hj_mem
      · simp only [Avoid, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hj_av
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_av.1⟩, hj_av.2, hj_mem⟩
    -- Pigeonhole: some single j ∈ B with xStar ∈ T j contains qm m for infinitely many m!
    choose jm hjm_B hjm_x hjm_q using hqm_cov
    have hinf : ∃ j : Fin n, Set.Infinite {m : ℕ | jm m = j} := by
      obtain ⟨j, hj⟩ := Finite.exists_infinite_fiber jm
      exact ⟨j, Set.infinite_coe_iff.mp hj⟩
    obtain ⟨j, hj_inf⟩ := hinf
    obtain ⟨m0, hm0⟩ := hj_inf.nonempty
    have hj_B : j ∈ B := hm0 ▸ hjm_B m0
    have hj_x : xStar ∈ T j := hm0 ▸ hjm_x m0
    -- By maximizer_is_vertex, T j has a frame anchored at xStar with unit vector wj!
    have hj_x' : xStar ∈ convexHull ℝ {p j, p j + (s j : ℝ) • u j, p j + (s j : ℝ) • R60 (u j)} := by
      rwa [← hT_eq j]
    have hj_max : ∀ y ∈ convexHull ℝ {p j, p j + (s j : ℝ) • u j, p j + (s j : ℝ) • R60 (u j)},
        @inner ℝ Plane _ v y ≤ @inner ℝ Plane _ v xStar := by
      intro y hy; exact hxStar_le j hj_B y (by rwa [hT_eq j])
    obtain ⟨wj, hwj, _, hTj_eq⟩ := maximizer_is_vertex (hu j) (hs_pos j) hj_x' hj_max
      (hv_edges j).1 (hv_edges j).2.1 (hv_edges j).2.2
    have hTj : T j = convexHull ℝ {xStar, xStar + (s j : ℝ) • wj, xStar + (s j : ℝ) • R60 wj} := by
      rw [hT_eq j, hTj_eq]
    -- Show i ≠ j because qm m0 ∉ T i (its R60 w coord is -tm * εm < 0!)
    have hij : i ≠ j := by
      intro heq
      have hqm0 : qm m0 ∈ T i := heq ▸ (hm0 ▸ hjm_q m0)
      rw [hTi, hull_eq_coords xStar w hw (s i : ℝ) (hs_pos i)] at hqm0
      have hsub : qm m0 - xStar = (tm m0) • w + (-(tm m0 * εm m0)) • R60 w := by
        simp only [qm, wm, smul_sub, smul_smul, add_sub_cancel_left, neg_smul]; abel
      have h2 := hqm0.2.1
      rw [hsub, basisCoords_unique w hw] at h2
      dsimp at h2
      have hpos : 0 < tm m0 * εm m0 := mul_pos (half_pos hδAll_pos) (div_pos hδAll_pos (by positivity))
      linarith
    -- Take coordinates of w in basis {wj, R60 wj}: (a, b) = basisCoords wj w
    set a := (basisCoords wj w).1
    set b := (basisCoords wj w).2
    -- Since qm m ∈ T j for arbitrarily large m, tm m * (basisCoords wj (wm m)).{1,2} ≥ 0
    have hab_nonneg : 0 ≤ a ∧ 0 ≤ b := by
      have hlim : ∀ ε > 0, -ε ≤ a ∧ -ε ≤ b := by
        intro ε hε
        have hc := continuous_basisCoords wj
        obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
        -- Find m ∈ {m | jm m = j} large enough that εm m < η
        obtain ⟨N, hN⟩ := exists_nat_gt (δAll / (2 * η))
        obtain ⟨m, hm_eq, hm_gt⟩ := hj_inf.exists_gt N
        have hqm_mem : qm m ∈ T j := hm_eq ▸ hjm_q m
        rw [hTj, hull_eq_coords xStar wj hwj (s j : ℝ) (hs_pos j)] at hqm_mem
        simp only [Set.mem_setOf_eq] at hqm_mem
        have hsub : qm m - xStar = tm m • wm m := by simp [qm]
        rw [hsub, basisCoords_smul] at hqm_mem
        have htm_pos : 0 < tm m := half_pos hδAll_pos
        have ha' : 0 ≤ (basisCoords wj (wm m)).1 := nonneg_of_mul_nonneg_right hqm_mem.1 htm_pos
        have hb' : 0 ≤ (basisCoords wj (wm m)).2 := nonneg_of_mul_nonneg_right hqm_mem.2.1 htm_pos
        have hdist_w : dist (wm m) w < η := by
          rw [dist_eq_norm]
          have : wm m - w = -(εm m • R60 w) := by simp [wm]
          rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδAll_pos (by positivity)),
            R60_norm, hw, mul_one]
          have hNm : (N : ℝ) < (m + 1 : ℝ) := by exact_mod_cast (by omega : N < m + 1)
          have : δAll / (2 * η) < (m + 1 : ℝ) := lt_trans hN hNm
          have h1 : δAll < (m + 1 : ℝ) * (2 * η) := (div_lt_iff₀ (by positivity)).mp this
          exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
        have hdist_bc := hball hdist_w
        rw [Prod.dist_eq, max_lt_iff] at hdist_bc
        have h1 : |(basisCoords wj (wm m)).1 - a| < ε := by simpa [Real.dist_eq] using hdist_bc.1
        have h2 : |(basisCoords wj (wm m)).2 - b| < ε := by simpa [Real.dist_eq] using hdist_bc.2
        rw [abs_lt] at h1 h2
        exact ⟨by linarith, by linarith⟩
      constructor
      · by_contra hlt; push_neg at hlt; linarith [(hlim (-a / 2) (by linarith)).1]
      · by_contra hlt; push_neg at hlt; linarith [(hlim (-b / 2) (by linarith)).2]
    -- Cannot have BOTH a > 0 and b > 0, else T j interior meets T i interior near w!
    have hnot_both : ¬ (0 < a ∧ 0 < b) := by
      rintro ⟨hap, hbp⟩
      have hc := continuous_basisCoords wj
      obtain ⟨η, hη, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt (min (a / 2) (b / 2)) (by positivity)
      set ε := min (η / 2) (1 / 2)
      have hε : 0 < ε := by positivity
      set w' := w + ε • R60 w
      have hdist_w : dist w' w < η := by
        rw [dist_eq_norm]; have : w' - w = ε • R60 w := by simp [w']
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε, R60_norm, hw, mul_one]
        linarith [min_le_left (η / 2) (1 / 2 : ℝ)]
      have hbc := hball hdist_w
      rw [Prod.dist_eq, max_lt_iff] at hbc
      have ha' : a / 2 < (basisCoords wj w').1 := by
        have h1 : |(basisCoords wj w').1 - a| < min (a / 2) (b / 2) := by simpa [Real.dist_eq] using hbc.1
        rw [abs_lt] at h1; linarith [min_le_left (a / 2) (b / 2)]
      have hb' : b / 2 < (basisCoords wj w').2 := by
        have h2 : |(basisCoords wj w').2 - b| < min (a / 2) (b / 2) := by simpa [Real.dist_eq] using hbc.2
        rw [abs_lt] at h2; linarith [min_le_right (a / 2) (b / 2)]
      set sum' := (basisCoords wj w').1 + (basisCoords wj w').2
      have hsum' : 0 < sum' := by linarith
      set t := min ((s i : ℝ) / (2 * (1 + ε))) ((s j : ℝ) / (2 * sum'))
      have ht : 0 < t := lt_min (div_pos (hs_pos i) (by linarith)) (div_pos (hs_pos j) (by positivity))
      have hi_int : xStar + t • w' ∈ interior (T i) := by
        rw [hTi, mem_interior_hull_iff xStar w hw (s i : ℝ) (hs_pos i)]
        have hsub : xStar + t • w' - xStar = t • w + (t * ε) • R60 w := by simp [w', smul_add, smul_smul]
        rw [hsub, basisCoords_unique w hw]
        have : t * (1 + ε) ≤ (s i : ℝ) / 2 := by
          have := min_le_left ((s i : ℝ) / (2 * (1 + ε))) ((s j : ℝ) / (2 * sum'))
          calc t * (1 + ε) ≤ ((s i : ℝ) / (2 * (1 + ε))) * (1 + ε) :=
                mul_le_mul_of_nonneg_right this (by linarith)
            _ = (s i : ℝ) / 2 := by field_simp [show (1 + ε) ≠ 0 by linarith]
        exact ⟨ht, mul_pos ht hε, by linarith [hs_pos i]⟩
      have hj_int : xStar + t • w' ∈ interior (T j) := by
        rw [hTj, mem_interior_hull_iff xStar wj hwj (s j : ℝ) (hs_pos j)]
        have hsub : xStar + t • w' - xStar = t • w' := by abel
        rw [hsub, basisCoords_smul]
        have : t * sum' ≤ (s j : ℝ) / 2 := by
          have := min_le_right ((s i : ℝ) / (2 * (1 + ε))) ((s j : ℝ) / (2 * sum'))
          calc t * sum' ≤ ((s j : ℝ) / (2 * sum')) * sum' :=
                mul_le_mul_of_nonneg_right this hsum'.le
            _ = (s j : ℝ) / 2 := by field_simp [hsum'.ne']
        exact ⟨mul_pos ht (by linarith), mul_pos ht (by linarith), by linarith [hs_pos j]⟩
      exact Set.disjoint_left.mp (hdisj i j hij) hi_int hj_int
    -- Therefore either a = 0 or b = 0!
    have hrep : w = a • wj + b • R60 wj := basisCoords_eq wj w hwj
    rcases eq_or_lt_of_le hab_nonneg.1 with ha0 | hap
    · -- a = 0 => w = b • R60 wj, b = 1 => R60 wj = w => wj = R60Inv w!
      have hw' : w = b • R60 wj := by rw [hrep, ← ha0, zero_smul, zero_add]
      have hb1 : b = 1 := by
        have := congrArg norm hw'
        rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hab_nonneg.2, R60_norm, hwj, mul_one] at this
        exact this.symm
      have hw_eq : R60 wj = w := by rw [hw', hb1, one_smul]
      have hwj_eq : wj = R60Inv w := by rw [← hw_eq, R60Inv_comp]
      exact ⟨j, hj_B, by rwa [hwj_eq, R60_comp_inv] at hTj⟩
    · -- b = 0 => w = a • wj, a = 1 => wj = w! Contradicts disjoint interiors of T i and T j!
      have hb0 : b = 0 := by
        rcases eq_or_lt_of_le hab_nonneg.2 with h | h
        · exact h.symm
        · exact absurd ⟨hap, h⟩ hnot_both
      have hw' : w = a • wj := by rw [hrep, hb0, zero_smul, add_zero]
      have ha1 : a = 1 := by
        have := congrArg norm hw'
        rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hab_nonneg.1, hwj, mul_one] at this
        exact this.symm
      have hwj_eq : wj = w := by rw [hw', ha1, one_smul]
      exfalso
      set t := min (s i : ℝ) (s j : ℝ) / 4
      have ht : 0 < t := div_pos (lt_min (hs_pos i) (hs_pos j)) (by norm_num)
      let z := xStar + t • w + t • R60 w
      have hz_i : z ∈ interior (T i) := by
        rw [hTi, mem_interior_hull_iff xStar w hw (s i : ℝ) (hs_pos i)]
        have hsub : z - xStar = t • w + t • R60 w := by simp [z]; abel
        rw [hsub, basisCoords_unique w hw]
        exact ⟨ht, ht, by dsimp [t]; linarith [min_le_left (s i : ℝ) (s j : ℝ), hs_pos i]⟩
      have hz_j : z ∈ interior (T j) := by
        rw [hTj, hwj_eq, mem_interior_hull_iff xStar w hw (s j : ℝ) (hs_pos j)]
        have hsub : z - xStar = t • w + t • R60 w := by simp [z]; abel
        rw [hsub, basisCoords_unique w hw]
        exact ⟨ht, ht, by dsimp [t]; linarith [min_le_right (s i : ℝ) (s j : ℝ), hs_pos j]⟩
      exact Set.disjoint_left.mp (hdisj i j hij) hz_i hz_j
  -- Now start from any i0 ∈ B containing xStar, and step 3 times!
  obtain ⟨i0, hi0_B, hi0_x⟩ := Set.mem_iUnion₂.mp hxStar_mem
  have hi0_x' : xStar ∈ convexHull ℝ {p i0, p i0 + (s i0 : ℝ) • u i0, p i0 + (s i0 : ℝ) • R60 (u i0)} := by
    rwa [← hT_eq i0]
  have hi0_max : ∀ y ∈ convexHull ℝ {p i0, p i0 + (s i0 : ℝ) • u i0, p i0 + (s i0 : ℝ) • R60 (u i0)},
      @inner ℝ Plane _ v y ≤ @inner ℝ Plane _ v xStar :=
    fun y hy => hxStar_le i0 hi0_B y (by rwa [hT_eq i0])
  obtain ⟨w0, hw0, hw0_cases, hTi0_eq⟩ := maximizer_is_vertex (hu i0) (hs_pos i0) hi0_x' hi0_max
    (hv_edges i0).1 (hv_edges i0).2.1 (hv_edges i0).2.2
  have hTi0 : T i0 = convexHull ℝ {xStar, xStar + (s i0 : ℝ) • w0, xStar + (s i0 : ℝ) • R60 w0} := by
    rw [hT_eq i0, hTi0_eq]
  have hw0_un : ¬ IsAligned uS w0 := by
    have hun0 : ¬ IsAligned uS (u i0) := (Finset.mem_filter.mp hi0_B).2
    rcases hw0_cases with rfl | rfl | rfl
    · exact hun0
    · exact fun h => hun0 (isAligned_R60_iff.mp (isAligned_R60_iff.mp h))
    · exact fun h => hun0 (isAligned_R60_iff.mp (isAligned_R60_iff.mp (isAligned_R60_iff.mp (isAligned_R60_iff.mp h))))
  have hw0_ne : @inner ℝ Plane _ v w0 ≠ 0 := by
    rcases hw0_cases with rfl | rfl | rfl
    · exact (hv_edges i0).1
    · exact (hv_edges i0).2.2
    · -- R60^4 (u i0) = -R60 (u i0)
      have h4 : R60 (R60 (R60 (R60 (u i0)))) = -R60 (u i0) := by
        rw [R60_cube]
      rw [h4, inner_neg_right, neg_ne_zero]
      exact (hv_edges i0).2.1
  -- Step 1, 2, 3 around xStar!
  obtain ⟨i1, hi1_B, hTi1⟩ := hstep i0 hi0_B w0 hw0 hw0_un hTi0
  have hw1 : ‖R60Inv w0‖ = 1 := by rw [R60Inv_norm, hw0]
  have hw1_un : ¬ IsAligned uS (R60Inv w0) := fun h => hw0_un (isAligned_R60Inv_iff.mp h)
  have hTi1' : T i1 = convexHull ℝ {xStar, xStar + (s i1 : ℝ) • R60Inv w0, xStar + (s i1 : ℝ) • R60 (R60Inv w0)} := by
    rwa [R60_comp_inv]
  obtain ⟨i2, hi2_B, hTi2⟩ := hstep i1 hi1_B (R60Inv w0) hw1 hw1_un hTi1'
  have hw2 : ‖R60Inv (R60Inv w0)‖ = 1 := by rw [R60Inv_norm, hw1]
  have hw2_un : ¬ IsAligned uS (R60Inv (R60Inv w0)) := fun h => hw1_un (isAligned_R60Inv_iff.mp h)
  have hTi2' : T i2 = convexHull ℝ {xStar, xStar + (s i2 : ℝ) • R60Inv (R60Inv w0), xStar + (s i2 : ℝ) • R60 (R60Inv (R60Inv w0))} := by
    rwa [R60_comp_inv]
  obtain ⟨i3, hi3_B, hTi3⟩ := hstep i2 hi2_B (R60Inv (R60Inv w0)) hw2 hw2_un hTi2'
  -- Now xStar + s_i0 • w0 ∈ T i0 and xStar + s_i3 • (-w0) ∈ T i3!
  have hmem0 : xStar + (s i0 : ℝ) • w0 ∈ T i0 := by rw [hTi0]; exact subset_convexHull ℝ _ (by simp)
  have hmem3 : xStar + (s i3 : ℝ) • (-w0) ∈ T i3 := by
    rw [hTi3, R60Inv_cube]; exact subset_convexHull ℝ _ (by simp)
  have hle0 : @inner ℝ Plane _ v (xStar + (s i0 : ℝ) • w0) ≤ @inner ℝ Plane _ v xStar :=
    hxStar_le i0 hi0_B _ hmem0
  have hle3 : @inner ℝ Plane _ v (xStar + (s i3 : ℝ) • (-w0)) ≤ @inner ℝ Plane _ v xStar :=
    hxStar_le i3 hi3_B _ hmem3
  rw [inner_add_right, inner_smul_right] at hle0 hle3
  rw [inner_neg_right] at hle3
  have h0 : @inner ℝ Plane _ v w0 ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) (hs_pos i0)
  have h3 : 0 ≤ @inner ℝ Plane _ v w0 := by
    have : (s i3 : ℝ) * (-@inner ℝ Plane _ v w0) ≤ 0 := by linarith
    have : -@inner ℝ Plane _ v w0 ≤ 0 := nonpos_of_mul_nonpos_right this (hs_pos i3)
    linarith
  exact hw0_ne (le_antisymm h0 h3)

end OMA.P_oeis_a290653_Part2

namespace OMA.P_oeis_a290653_Part3A

structure Tile where
  isDown : Bool
  birth : Nat
  death : Nat
  deriving DecidableEq

inductive Wit where
  | d (i j : Nat) (D : Int) (w : List Int)
  | p (i : Nat) (D C : Int) (w : List Int)

def getW : List Int → Nat → Int
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => getW xs k

def getTile : List Tile → Nat → Option Tile
  | [], _ => none
  | t :: _, 0 => some t
  | _ :: ts, k + 1 => getTile ts k

def tileMult (w : List Int) (t : Tile) : Int :=
  if t.isDown then getW w t.death else if t.birth == 0 then getW w 0 else -(getW w t.birth)

def lhsCoeff (tiles : List Tile) (E : Nat) (w : List Int) (k : Nat) : Int :=
  let w0 := getW w 0
  let base : Int := (if k == 0 then w0 else 0) + (if k == E + 1 then -w0 else 0)
  tiles.foldl (fun acc t =>
    let m : Int := if t.isDown then getW w t.death else if t.birth == 0 then w0 else -(getW w t.birth)
    let acc1 := if k == t.death then acc + m else acc
    if k == t.birth then acc1 - m else acc1) base

def checkAllCols (tiles : List Tile) (E : Nat) (w : List Int) (rhs : Nat → Int) : Nat → Bool
  | 0 => true
  | k + 1 => (lhsCoeff tiles E w k == rhs k) && checkAllCols tiles E w rhs k

def checkLeaf (tiles : List Tile) (E : Nat) (wit : Wit) : Bool :=
  match wit with
  | .d i j D w =>
    if i < j && D > 0 then
      match getTile tiles i, getTile tiles j with
      | some ti, some tj =>
        if ti.isDown == tj.isDown then
          let rhs (k : Nat) : Int :=
            (if k == ti.death then D else 0) + (if k == ti.birth then -D else 0) +
            (if k == tj.death then -D else 0) + (if k == tj.birth then D else 0)
          checkAllCols tiles E w rhs (E + 2)
        else false
      | _, _ => false
    else false
  | .p i D C w =>
    if D > 0 && C >= 0 then
      match getTile tiles i with
      | some ti =>
        let rhs (k : Nat) : Int :=
          (if k == ti.death then D else 0) + (if k == ti.birth then -D else 0) +
          (if k == E + 1 then C else 0) + (if k == 0 then -C else 0)
        checkAllCols tiles E w rhs (E + 2)
      | none => false
    else false

def hasSameTypeBirth : List (Bool × Nat) → Bool
  | [] => false
  | (d, b) :: rest =>
    rest.any (fun (d', b') => d' == d && b' == b) || hasSameTypeBirth rest

def mkNewF (startDown : Bool) (e : Nat) : Nat → List (Bool × Nat)
  | 0 => []
  | m + 1 => (startDown, e) :: mkNewF (!startDown) e m

def prependDead (e : Nat) : List (Bool × Nat) → List Tile → List Tile
  | [], acc => acc
  | (d, b) :: rest, acc => ⟨d, b, e⟩ :: prependDead e rest acc

def foldRange (n : Nat) (f : Nat → List Wit → Option (List Wit)) (ws : List Wit) : Option (List Wit) :=
  go 0 n ws
where
  go : Nat → Nat → List Wit → Option (List Wit)
    | _, 0, ws => some ws
    | idx, rem + 1, ws =>
      match f idx ws with
      | none => none
      | some ws' => go (idx + 1) rem ws'

def checkDFS : Nat → List (Bool × Nat) → List Tile → Nat → Nat → Nat → Nat → List Wit → Option (List Wit)
  | 0, _, _, _, _, _, _, _ => none
  | fuel' + 1, F, closed, nCur, E, minR, targetN, ws =>
    match F with
    | [(dLast, bLast)] =>
      if nCur == targetN then
        match ws with
        | wit :: ws' =>
          if checkLeaf (⟨dLast, bLast, E + 1⟩ :: closed) E wit then some ws' else none
        | [] => none
      else some ws
    | _ =>
      let rem := targetN - nCur
      if rem < 1 then some ws
      else
        let k := F.length
        let nextE := E + 1
        foldRange k (fun l ws1 =>
          foldRange k (fun r ws2 =>
            if r < l || r < minR then some ws2
            else
              let dead := (F.drop l).take (r - l + 1)
              match dead with
              | [(false, _)] => some ws2
              | _ =>
                if hasSameTypeBirth dead then some ws2
                else
                  match dead.head?, dead.getLast? with
                  | some (sDown, _), some (eDown, _) =>
                    let minM := if !sDown && !eDown then 1 else if sDown != eDown then 2 else 3
                    let closed2 := prependDead nextE dead closed
                    let cnt := if rem < minM then 0 else (rem - minM) / 2 + 1
                    let pref := F.take l
                    let suff := F.drop (r + 1)
                    foldRange cnt (fun q ws3 =>
                      let mOut := minM + 2 * q
                      let newK := k - (r - l + 1) + mOut
                      let newRem := rem - mOut
                      if newK == 1 && newRem != 0 then some ws3
                      else if newK > 1 && newRem < 1 then some ws3
                      else
                        let F2 := pref ++ mkNewF sDown nextE mOut ++ suff
                        checkDFS fuel' F2 closed2 (nCur + mOut) nextE l targetN ws3) ws2
                  | _, _ => none) ws1) ws

def checkN (n : Nat) (ws : List Wit) : Bool :=
  let maxU0 := n / 2
  let res := foldRange (maxU0 + 1) (fun u0 ws1 =>
    if u0 < 2 || 2 * u0 - 1 > n - 1 then some ws1
    else
      let m := 2 * u0 - 1
      let F := mkNewF false 0 m
      checkDFS (n + 1) F [] m 0 0 n ws1) ws
  res.isSome

-- Soundness of checkLeaf

def eqVal (tiles : List Tile) (E : Nat) (Y : Nat → ℝ) (e : Nat) : ℝ :=
  if e == 0 then
    ((tiles.filter (fun t => !t.isDown && t.birth == 0)).map (fun t => Y t.death - Y 0)).sum -
      (Y (E + 1) - Y 0)
  else
    ((tiles.filter (fun t => t.isDown && t.death == e)).map (fun t => Y e - Y t.birth)).sum -
    ((tiles.filter (fun t => !t.isDown && t.birth == e)).map (fun t => Y t.death - Y e)).sum

structure ValidLeaf (tiles : List Tile) (E : Nat) (Y : Nat → ℝ) : Prop where
  hL : Y 0 < Y (E + 1)
  hpos : ∀ t ∈ tiles, Y t.birth < Y t.death
  hbnd : ∀ t ∈ tiles, t.birth ≤ E ∧ t.death ≤ E + 1 ∧ (t.isDown = true → 1 ≤ t.death ∧ t.death ≤ E)
  hperf : ∀ i j, i < j → ∀ ti tj, getTile tiles i = some ti → getTile tiles j = some tj →
    ti.isDown = tj.isDown → Y ti.death - Y ti.birth ≠ Y tj.death - Y tj.birth
  heq : ∀ e ≤ E, eqVal tiles E Y e = 0

lemma getTile_mem {tiles : List Tile} {i : Nat} {t : Tile} (h : getTile tiles i = some t) :
    t ∈ tiles := by
  induction tiles generalizing i with
  | nil => simp [getTile] at h
  | cons x xs ih =>
    cases i with
    | zero => simp [getTile] at h; rw [h]; exact List.mem_cons_self ..
    | succ k => simp [getTile] at h; exact List.mem_cons_of_mem x (ih h)

lemma checkAllCols_true {tiles : List Tile} {E : Nat} {w : List Int} {rhs : Nat → Int} {m : Nat}
    (h : checkAllCols tiles E w rhs m = true) : ∀ k < m, lhsCoeff tiles E w k = rhs k := by
  induction m with
  | zero => intro k hk; omega
  | succ m' ih =>
    simp only [checkAllCols, Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    by_cases hkm : k = m'
    · subst hkm; exact h.1
    · exact ih h.2 k (by omega)

lemma sum_delta {m idx : Nat} (hidx : idx < m) (c : Int) (Y : Nat → ℝ) :
    ∑ k ∈ Finset.range m, ((if k == idx then c else 0 : Int) : ℝ) * Y k = (c : ℝ) * Y idx := by
  rw [Finset.sum_eq_single idx]
  · simp
  · intro k _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_range.mpr hidx) hnot

lemma lhsCoeff_foldl_shift (tiles : List Tile) (w : List Int) (k : Nat) (acc : Int) :
    tiles.foldl (fun a t =>
      let m : Int := if t.isDown then getW w t.death else if t.birth == 0 then getW w 0 else -(getW w t.birth)
      let a1 := if k == t.death then a + m else a
      if k == t.birth then a1 - m else a1) acc =
    acc + (tiles.map (fun t =>
      let m := tileMult w t
      (if k == t.death then m else 0) + (if k == t.birth then -m else 0))).sum := by
  induction tiles generalizing acc with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    change (if k == t.birth then (if k == t.death then acc + tileMult w t else acc) - tileMult w t
            else (if k == t.death then acc + tileMult w t else acc)) + _ = _
    split_ifs <;> ring

lemma sum_lhsCoeff_eq (tiles : List Tile) (E : Nat) (w : List Int) (Y : Nat → ℝ)
    (hbnd : ∀ t ∈ tiles, t.birth ≤ E ∧ t.death ≤ E + 1) :
    ∑ k ∈ Finset.range (E + 2), (lhsCoeff tiles E w k : ℝ) * Y k =
      -(getW w 0 : ℝ) * (Y (E + 1) - Y 0) +
        (tiles.map (fun t => (tileMult w t : ℝ) * (Y t.death - Y t.birth))).sum := by
  have hterm : ∀ k ∈ Finset.range (E + 2),
      (lhsCoeff tiles E w k : ℝ) * Y k =
        (((if k == 0 then getW w 0 else 0 : Int) : ℝ) * Y k +
         ((if k == E + 1 then -(getW w 0) else 0 : Int) : ℝ) * Y k) +
        (tiles.map (fun t =>
          (((if k == t.death then tileMult w t else 0 : Int) : ℝ) * Y k +
           ((if k == t.birth then -(tileMult w t) else 0 : Int) : ℝ) * Y k))).sum := by
    intro k _
    unfold lhsCoeff
    rw [lhsCoeff_foldl_shift]
    push_cast
    rw [add_mul, add_mul]
    congr 1
    rw [List.map_map, ← List.sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro t _
    simp only [Function.comp_apply]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [sum_delta (by omega : 0 < E + 2), sum_delta (by omega : E + 1 < E + 2)]
  have hswap :
      ∑ k ∈ Finset.range (E + 2),
        (tiles.map (fun t =>
          (((if k == t.death then tileMult w t else 0 : Int) : ℝ) * Y k +
           ((if k == t.birth then -(tileMult w t) else 0 : Int) : ℝ) * Y k))).sum =
      (tiles.map (fun t => (tileMult w t : ℝ) * (Y t.death - Y t.birth))).sum := by
    clear hterm
    induction tiles with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      have ht := hbnd t (List.mem_cons_self ..)
      rw [sum_delta (by omega : t.death < E + 2), sum_delta (by omega : t.birth < E + 2)]
      rw [ih (fun u hu => hbnd u (List.mem_cons_of_mem t hu))]
      push_cast; ring
  rw [hswap]; push_cast; ring

lemma sum_w_eqVal_eq (tiles : List Tile) (E : Nat) (w : List Int) (Y : Nat → ℝ)
    (hbnd : ∀ t ∈ tiles, t.birth ≤ E ∧ t.death ≤ E + 1 ∧ (t.isDown = true → 1 ≤ t.death ∧ t.death ≤ E)) :
    ∑ e ∈ Finset.range (E + 1), (getW w e : ℝ) * eqVal tiles E Y e =
      -(getW w 0 : ℝ) * (Y (E + 1) - Y 0) +
        (tiles.map (fun t => (tileMult w t : ℝ) * (Y t.death - Y t.birth))).sum := by
  induction tiles with
  | nil =>
    rw [Finset.sum_eq_single 0]
    · simp [eqVal]; ring
    · intro e _ he0; simp [eqVal, he0]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  | cons t ts ih =>
    have hts := ih (fun u hu => hbnd u (List.mem_cons_of_mem t hu))
    have ht := hbnd t (List.mem_cons_self ..)
    -- Split eqVal on t :: ts = eqVal on ts + contribution of t
    have hsplit : ∀ e ∈ Finset.range (E + 1),
        (getW w e : ℝ) * eqVal (t :: ts) E Y e =
          (getW w e : ℝ) * eqVal ts E Y e +
          (if e = 0 then if !t.isDown && t.birth == 0 then (getW w 0 : ℝ) * (Y t.death - Y 0) else 0
           else (if t.isDown && t.death == e then (getW w e : ℝ) * (Y e - Y t.birth) else 0) -
                (if !t.isDown && t.birth == e then (getW w e : ℝ) * (Y t.death - Y e) else 0)) := by
      intro e _
      unfold eqVal
      by_cases he0 : e = 0
      · subst he0; simp only [beq_self_eq_true, ↓reduceIte, List.filter_cons]
        by_cases hc : (!t.isDown && t.birth == 0) = true <;> simp [hc] <;> ring
      · simp only [he0, beq_iff_eq, ↓reduceIte, List.filter_cons]
        by_cases hc1 : (t.isDown && t.death == e) = true <;>
          by_cases hc2 : (!t.isDown && t.birth == e) = true <;>
          simp [hc1, hc2] <;> ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hts]
    simp only [List.map_cons, List.sum_cons]
    -- Show the sum over e of t's contribution equals tileMult w t * (Y t.death - Y t.birth)
    have ht_sum :
        ∑ e ∈ Finset.range (E + 1),
          (if e = 0 then if !t.isDown && t.birth == 0 then (getW w 0 : ℝ) * (Y t.death - Y 0) else 0
           else (if t.isDown && t.death == e then (getW w e : ℝ) * (Y e - Y t.birth) else 0) -
                (if !t.isDown && t.birth == e then (getW w e : ℝ) * (Y t.death - Y e) else 0)) =
        (tileMult w t : ℝ) * (Y t.death - Y t.birth) := by
      cases hdown : t.isDown
      · -- UP tile: isDown = false
        by_cases hb0 : t.birth = 0
        · rw [Finset.sum_eq_single 0]
          · simp [tileMult, hdown, hb0]
          · intro e _ he0; simp [he0, hdown, hb0, Ne.symm he0]
          · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
        · rw [Finset.sum_eq_single t.birth]
          · simp [tileMult, hdown, hb0]
          · intro e _ hne
            by_cases he0 : e = 0
            · simp [he0, hdown, hb0]
            · simp [he0, hdown, Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · -- DOWN tile: isDown = true, 1 ≤ t.death ≤ E
        have htd := ht.2.2 hdown
        rw [Finset.sum_eq_single t.death]
        · have hne0 : t.death ≠ 0 := by omega
          simp [tileMult, hdown, hne0]
        · intro e _ hne
          by_cases he0 : e = 0
          · simp [he0, hdown]
          · simp [he0, hdown, Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    rw [ht_sum]; ring

theorem checkLeaf_sound {tiles : List Tile} {E : Nat} {wit : Wit} {Y : Nat → ℝ}
    (hcheck : checkLeaf tiles E wit = true) (hv : ValidLeaf tiles E Y) : False := by
  have hzero : ∀ w : List Int,
      ∑ k ∈ Finset.range (E + 2), (lhsCoeff tiles E w k : ℝ) * Y k = 0 := by
    intro w
    rw [sum_lhsCoeff_eq tiles E w Y (fun t ht => ⟨(hv.hbnd t ht).1, (hv.hbnd t ht).2.1⟩)]
    rw [← sum_w_eqVal_eq tiles E w Y hv.hbnd]
    apply Finset.sum_eq_zero
    intro e he
    rw [hv.heq e (Nat.lt_succ_iff.mp (Finset.mem_range.mp he)), mul_zero]
  cases wit with
  | d i j D w =>
    simp only [checkLeaf] at hcheck
    split_ifs at hcheck with hijD
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hijD
      cases hti : getTile tiles i with
      | none => simp [hti] at hcheck
      | some ti =>
        cases htj : getTile tiles j with
        | none => simp [hti, htj] at hcheck
        | some tj =>
          simp only [hti, htj] at hcheck
          split_ifs at hcheck with hsame
          · simp only [beq_iff_eq] at hsame
            have hcols := checkAllCols_true hcheck
            have hsum0 := hzero w
            have hrhs : ∑ k ∈ Finset.range (E + 2), (lhsCoeff tiles E w k : ℝ) * Y k =
                (D : ℝ) * ((Y ti.death - Y ti.birth) - (Y tj.death - Y tj.birth)) := by
              have hcongr : ∀ k ∈ Finset.range (E + 2),
                  (lhsCoeff tiles E w k : ℝ) * Y k =
                    (((if k == ti.death then D else 0 : Int) : ℝ) * Y k +
                     ((if k == ti.birth then -D else 0 : Int) : ℝ) * Y k) +
                    (((if k == tj.death then -D else 0 : Int) : ℝ) * Y k +
                     ((if k == tj.birth then D else 0 : Int) : ℝ) * Y k) := by
                intro k hk
                rw [hcols k (Finset.mem_range.mp hk)]
                push_cast; ring
              rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
                Finset.sum_add_distrib, Finset.sum_add_distrib]
              have hbi := hv.hbnd ti (getTile_mem hti)
              have hbj := hv.hbnd tj (getTile_mem htj)
              rw [sum_delta (by omega : ti.death < E + 2), sum_delta (by omega : ti.birth < E + 2),
                  sum_delta (by omega : tj.death < E + 2), sum_delta (by omega : tj.birth < E + 2)]
              push_cast; ring
            rw [hrhs] at hsum0
            have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (show D ≠ 0 by omega)
            have hdiff : (Y ti.death - Y ti.birth) - (Y tj.death - Y tj.birth) = 0 :=
              (mul_eq_zero.mp hsum0).resolve_left hD0
            exact hv.hperf i j hijD.1 ti tj hti htj hsame (sub_eq_zero.mp hdiff)
  | p i D C w =>
    simp only [checkLeaf] at hcheck
    split_ifs at hcheck with hDC
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hDC
      cases hti : getTile tiles i with
      | none => simp [hti] at hcheck
      | some ti =>
        simp only [hti] at hcheck
        have hcols := checkAllCols_true hcheck
        have hsum0 := hzero w
        have hrhs : ∑ k ∈ Finset.range (E + 2), (lhsCoeff tiles E w k : ℝ) * Y k =
            (D : ℝ) * (Y ti.death - Y ti.birth) + (C : ℝ) * (Y (E + 1) - Y 0) := by
          have hcongr : ∀ k ∈ Finset.range (E + 2),
              (lhsCoeff tiles E w k : ℝ) * Y k =
                (((if k == ti.death then D else 0 : Int) : ℝ) * Y k +
                 ((if k == ti.birth then -D else 0 : Int) : ℝ) * Y k) +
                (((if k == E + 1 then C else 0 : Int) : ℝ) * Y k +
                 ((if k == 0 then -C else 0 : Int) : ℝ) * Y k) := by
            intro k hk
            rw [hcols k (Finset.mem_range.mp hk)]
            push_cast; ring
          rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
            Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hbi := hv.hbnd ti (getTile_mem hti)
          rw [sum_delta (by omega : ti.death < E + 2), sum_delta (by omega : ti.birth < E + 2),
              sum_delta (by omega : E + 1 < E + 2), sum_delta (by omega : 0 < E + 2)]
          push_cast; ring
        rw [hrhs] at hsum0
        have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDC.1
        have hCnn : (0 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hDC.2
        have hspos : 0 < Y ti.death - Y ti.birth := sub_pos.mpr (hv.hpos ti (getTile_mem hti))
        have hLpos : 0 < Y (E + 1) - Y 0 := sub_pos.mpr hv.hL
        nlinarith

-- Soundness of foldRange and checkDFS

lemma foldRange_go_some_mem (f : Nat → List Wit → Option (List Wit)) (idx rem : Nat)
    (ws ws' : List Wit) (h : foldRange.go f idx rem ws = some ws') :
    ∀ j, idx ≤ j → j < idx + rem → ∃ ws1 ws2, f j ws1 = some ws2 := by
  induction rem generalizing idx ws with
  | zero => intro j h1 h2; omega
  | succ rem' ih =>
    simp only [foldRange.go] at h
    cases hf : f idx ws with
    | none => simp [hf] at h
    | some ws1 =>
      simp only [hf] at h
      intro j h1 h2
      by_cases hj : j = idx
      · subst hj; exact ⟨ws, ws1, hf⟩
      · exact ih (idx + 1) ws1 h j (by omega) (by omega)

lemma foldRange_some_mem {n : Nat} {f : Nat → List Wit → Option (List Wit)} {ws ws' : List Wit}
    (h : foldRange n f ws = some ws') : ∀ j < n, ∃ ws1 ws2, f j ws1 = some ws2 := by
  intro j hj
  exact foldRange_go_some_mem f 0 n ws ws' h j (Nat.zero_le _) (by omega)

/-- Inductive trace matching checkDFS. -/
inductive ValidTrace (targetN : Nat) :
    List (Bool × Nat) → List Tile → Nat → Nat → Nat → (Nat → ℝ) → Prop where
  | done (dLast : Bool) (bLast E minR : Nat) (closed : List Tile) (Y : Nat → ℝ)
      (hleaf : ValidLeaf (⟨dLast, bLast, E + 1⟩ :: closed) E Y) :
      ValidTrace targetN [(dLast, bLast)] closed targetN E minR Y
  | step (F : List (Bool × Nat)) (closed : List Tile) (nCur E minR l r mOut : Nat)
      (sDown eDown : Bool) (bFirst bLast : Nat) (Y : Nat → ℝ)
      (hF : 2 ≤ F.length)
      (hlr : l ≤ r) (hr : r < F.length) (hmin : minR ≤ r)
      (hnotU : (F.drop l).take (r - l + 1) ≠ [(false, bFirst)])
      (hnodup : hasSameTypeBirth ((F.drop l).take (r - l + 1)) = false)
      (hhead : ((F.drop l).take (r - l + 1)).head? = some (sDown, bFirst))
      (hlast : ((F.drop l).take (r - l + 1)).getLast? = some (eDown, bLast))
      (hm_min : (if !sDown && !eDown then 1 else if sDown != eDown then 2 else 3) ≤ mOut)
      (hm_par : (mOut - (if !sDown && !eDown then 1 else if sDown != eDown then 2 else 3)) % 2 = 0)
      (hm_le : nCur + mOut ≤ targetN)
      (hnext : ValidTrace targetN
        (F.take l ++ mkNewF sDown (E + 1) mOut ++ F.drop (r + 1))
        (prependDead (E + 1) ((F.drop l).take (r - l + 1)) closed)
        (nCur + mOut) (E + 1) l Y) :
      ValidTrace targetN F closed nCur E minR Y

lemma validTrace_nCur_le {targetN : Nat} {F : List (Bool × Nat)} {closed : List Tile}
    {nCur E minR : Nat} {Y : Nat → ℝ} (ht : ValidTrace targetN F closed nCur E minR Y) :
    nCur ≤ targetN ∧ (F.length = 1 → nCur = targetN) ∧ (2 ≤ F.length → nCur < targetN) := by
  cases ht with
  | done => exact ⟨le_rfl, fun _ => rfl, by simp⟩
  | step _ _ _ _ _ _ _ mOut sDown eDown _ _ _ hF _ _ _ _ _ _ _ hm_min _ hm_le _ =>
    have hm_pos : 1 ≤ mOut := by
      have : 1 ≤ (if !sDown && !eDown then 1 else if sDown != eDown then 2 else 3) := by
        split_ifs <;> omega
      omega
    exact ⟨by omega, fun h1 => by omega, fun _ => by omega⟩

theorem checkDFS_sound {targetN : Nat} {F : List (Bool × Nat)} {closed : List Tile}
    {nCur E minR : Nat} {Y : Nat → ℝ}
    (ht : ValidTrace targetN F closed nCur E minR Y) :
    ∀ (fuel : Nat) (ws ws' : List Wit),
      targetN - nCur + 1 ≤ fuel →
      checkDFS fuel F closed nCur E minR targetN ws = some ws' → False := by
  induction ht with
  | done dLast bLast E minR closed Y hleaf =>
    intro fuel ws ws' hfuel hchk
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [checkDFS, beq_self_eq_true, ↓reduceIte] at hchk
      cases ws with
      | nil => simp at hchk
      | cons wit ws1 =>
        simp only at hchk
        split_ifs at hchk with hcl
        exact checkLeaf_sound hcl hleaf
  | step F closed nCur E minR l r mOut sDown eDown bFirst bLast Y
      hF hlr hr hmin hnotU hnodup hhead hlast hm_min hm_par hm_le hnext ih =>
    intro fuel ws ws' hfuel hchk
    cases fuel with
    | zero => omega
    | succ fuel' =>
      -- Since F.length ≥ 2, F is not a singleton!
      have hnot_sing : ∀ p : Bool × Nat, F ≠ [p] := by
        intro p hp; rw [hp] at hF; simp at hF
      have hm_pos : 1 ≤ mOut := by
        have : 1 ≤ (if !sDown && !eDown then 1 else if sDown != eDown then 2 else 3) := by
          split_ifs <;> omega
        omega
      have hrem : 1 ≤ targetN - nCur := by omega
      -- Unfold checkDFS on non-singleton F
      cases hF_eq : F with
      | nil => rw [hF_eq] at hF; simp at hF
      | cons a rest =>
        cases hrest : rest with
        | nil => rw [hF_eq, hrest] at hF; simp at hF
        | cons b rest2 =>
          have hF_full : F = a :: b :: rest2 := by rw [hF_eq, hrest]
          rw [hF_full] at hchk
          simp only [checkDFS, Nat.not_lt.mpr hrem, ↓reduceIte] at hchk
          -- Extract l branch
          have hl_lt : l < (a :: b :: rest2).length := by rw [← hF_full]; omega
          obtain ⟨ws1, ws1', hchk_l⟩ := foldRange_some_mem hchk l hl_lt
          -- Extract r branch
          have hr_lt : r < (a :: b :: rest2).length := by rw [← hF_full]; omega
          obtain ⟨ws2, ws2', hchk_r⟩ := foldRange_some_mem hchk_l r hr_lt
          have hnot_rl : ¬ (r < l || r < minR) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
          simp only [Bool.eq_false_iff.mpr hnot_rl, Bool.false_eq_true, ↓reduceIte] at hchk_r
          -- Rewrite F back
          rw [← hF_full] at hchk_r
          -- Match on dead := (F.drop l).take (r - l + 1)
          set dead := (F.drop l).take (r - l + 1)
          have hdead_not_single_u : ∀ x, dead ≠ [(false, x)] := by
            intro x hx
            have hhd := hhead
            rw [hx] at hhd
            simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhd
            exact hnotU (by rw [hx, hhd.2])
          have hbranch :
              (if hasSameTypeBirth dead then some ws2
               else match dead.head?, dead.getLast? with
               | some (sD, _), some (eD, _) =>
                 let minM := if !sD && !eD then 1 else if sD != eD then 2 else 3
                 let closed2 := prependDead (E + 1) dead closed
                 let cnt := if targetN - nCur < minM then 0 else (targetN - nCur - minM) / 2 + 1
                 let pref := F.take l
                 let suff := F.drop (r + 1)
                 foldRange cnt (fun q ws3 =>
                   let mO := minM + 2 * q
                   let newK := F.length - (r - l + 1) + mO
                   let newRem := targetN - nCur - mO
                   if newK == 1 && newRem != 0 then some ws3
                   else if newK > 1 && newRem < 1 then some ws3
                   else
                     let F2 := pref ++ mkNewF sD (E + 1) mO ++ suff
                     checkDFS fuel' F2 closed2 (nCur + mO) (E + 1) l targetN ws3) ws2
               | _, _ => none) = some ws2' := by
            cases hdead : dead with
            | nil => simpa [hdead] using hchk_r
            | cons p1 ps =>
              cases ps with
              | nil =>
                cases p1 with
                | mk d1 b1 =>
                  cases d1
                  · exact absurd hdead (hdead_not_single_u b1)
                  · simpa [hdead] using hchk_r
              | cons p2 ps2 =>
                simpa [hdead] using hchk_r
          rw [hnodup, hhead, hlast] at hbranch
          simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
          set minM := if !sDown && !eDown then 1 else if sDown != eDown then 2 else 3
          have hrem_ge : ¬ (targetN - nCur < minM) := by omega
          simp only [hrem_ge, ↓reduceIte] at hbranch
          let q := (mOut - minM) / 2
          have hq_lt : q < (targetN - nCur - minM) / 2 + 1 := by omega
          have hmOut_eq : minM + 2 * q = mOut := by omega
          obtain ⟨ws3, ws3', hchk_q⟩ := foldRange_some_mem hbranch q hq_lt
          simp only [hmOut_eq] at hchk_q
          -- Check newK and newRem guards match ValidTrace invariants!
          have hF2_len : (F.take l ++ mkNewF sDown (E + 1) mOut ++ F.drop (r + 1)).length =
              F.length - (r - l + 1) + mOut := by
            have hmk : ∀ sd e m, (mkNewF sd e m).length = m := by
              intro sd e m; induction m generalizing sd with
              | zero => rfl
              | succ m' ihm => simp [mkNewF, ihm]
            simp only [List.length_append, List.length_take, List.length_drop, hmk]
            omega
          have hnext_inv := validTrace_nCur_le hnext
          have hg1 : ¬ ((F.length - (r - l + 1) + mOut == 1) && (targetN - nCur - mOut != 0)) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, not_and]
            intro h1
            have := hnext_inv.2.1 (by rw [hF2_len]; exact h1)
            omega
          have hg2 : ¬ (decide (F.length - (r - l + 1) + mOut > 1) && decide (targetN - nCur - mOut < 1)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
            intro h2
            have := hnext_inv.2.2 (by rw [hF2_len]; omega)
            omega
          simp only [Bool.eq_false_iff.mpr hg1, Bool.eq_false_iff.mpr hg2, ↓reduceIte] at hchk_q
          exact ih fuel' ws3 ws3' (by omega) hchk_q

theorem checkN_sound {n : Nat} {ws : List Wit} (hchk : checkN n ws = true)
    {u0 : Nat} (hu0 : 2 ≤ u0) (hm : 2 * u0 - 1 ≤ n - 1) {Y : Nat → ℝ}
    (ht : ValidTrace n (mkNewF false 0 (2 * u0 - 1)) [] (2 * u0 - 1) 0 0 Y) : False := by
  unfold checkN at hchk
  rw [Option.isSome_iff_exists] at hchk
  obtain ⟨ws', hfold⟩ := hchk
  have hu0_lt : u0 < n / 2 + 1 := by omega
  obtain ⟨ws1, ws2, hstep⟩ := foldRange_some_mem hfold u0 hu0_lt
  have hcond : ¬ (decide (u0 < 2) || decide (2 * u0 - 1 > n - 1)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega
  simp only [Bool.eq_false_iff.mpr hcond, ↓reduceIte] at hstep
  exact checkDFS_sound ht (n + 1) ws1 ws2 (by omega) hstep



-- ============================================================
-- Part 3B-1: Unordered RawSeq -> Canonical ValidTrace via Lex-Min Adjacent Swaps
-- ============================================================

def minM (sDown eDown : Bool) : Nat :=
  if !sDown && !eDown then 1 else if sDown != eDown then 2 else 3

lemma mkNewF_length (sDown : Bool) (e m : Nat) : (mkNewF sDown e m).length = m := by
  induction m generalizing sDown with
  | zero => rfl
  | succ m' ih => simp [mkNewF, ih]

lemma mkNewF_map_snd (sDown : Bool) (e m : Nat) (f : Nat → Nat) :
    (mkNewF sDown e m).map (fun p => (p.1, f p.2)) = mkNewF sDown (f e) m := by
  induction m generalizing sDown with
  | zero => rfl
  | succ m' ih => simp [mkNewF, ih]

lemma mem_mkNewF_snd {sDown : Bool} {e m : Nat} {p : Bool × Nat} (hp : p ∈ mkNewF sDown e m) :
    p.2 = e := by
  induction m generalizing sDown with
  | zero => simp [mkNewF] at hp
  | succ m' ih =>
    simp only [mkNewF, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · rfl
    · exact ih hp'

lemma prependDead_eq (e : Nat) (dead : List (Bool × Nat)) (closed : List Tile) :
    prependDead e dead closed = dead.map (fun p => ⟨p.1, p.2, e⟩) ++ closed := by
  induction dead with
  | nil => rfl
  | cons p ps ih =>
    cases p; simp [prependDead, ih]

lemma getTile_eq_getElem? (tiles : List Tile) (i : Nat) : getTile tiles i = tiles[i]? := by
  induction tiles generalizing i with
  | nil => simp [getTile]
  | cons t ts ih =>
    cases i with
    | zero => simp [getTile]
    | succ k => simp [getTile, ih]

def PairwisePerf (tiles : List Tile) (Y : Nat → ℝ) : Prop :=
  tiles.Pairwise (fun t1 t2 => t1.isDown = t2.isDown → Y t1.death - Y t1.birth ≠ Y t2.death - Y t2.birth)

lemma pairwisePerf_iff_hperf (tiles : List Tile) (Y : Nat → ℝ) :
    PairwisePerf tiles Y ↔
      ∀ i j, i < j → ∀ ti tj, getTile tiles i = some ti → getTile tiles j = some tj →
        ti.isDown = tj.isDown → Y ti.death - Y ti.birth ≠ Y tj.death - Y tj.birth := by
  unfold PairwisePerf
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hij ti tj hti htj hsame
    rw [getTile_eq_getElem?] at hti htj
    have hi : i < tiles.length := by
      by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hti
    have hj : j < tiles.length := by
      by_contra hge; simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htj
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hti
    rw [List.getElem?_eq_getElem hj, Option.some.injEq] at htj
    subst hti; subst htj
    exact h i j hi hj hij hsame
  · intro h i j hi hj hij hsame
    exact h i j hij tiles[i] tiles[j]
      (by rw [getTile_eq_getElem?, List.getElem?_eq_getElem hi])
      (by rw [getTile_eq_getElem?, List.getElem?_eq_getElem hj]) hsame

lemma validLeaf_perm {tiles tiles' : List Tile} {E : Nat} {Y : Nat → ℝ}
    (hp : tiles'.Perm tiles) (hv : ValidLeaf tiles E Y) : ValidLeaf tiles' E Y := by
  refine ⟨hv.hL, fun t ht => hv.hpos t (hp.subset ht), fun t ht => hv.hbnd t (hp.subset ht), ?_, ?_⟩
  · rw [← pairwisePerf_iff_hperf]
    have hp0 : PairwisePerf tiles Y := (pairwisePerf_iff_hperf tiles Y).mpr hv.hperf
    refine (List.Perm.pairwise_iff ?_ hp).mpr hp0
    intro a b hab hs; exact Ne.symm (hab hs.symm)
  · intro e he
    have heq := hv.heq e he
    unfold eqVal at heq ⊢
    by_cases he0 : e = 0
    · subst he0; simp only [beq_self_eq_true, ↓reduceIte] at heq ⊢
      have hf := (hp.filter (fun t => !t.isDown && t.birth == 0)).map (fun t => Y t.death - Y 0)
      rw [hf.sum_eq]; exact heq
    · simp only [beq_iff_eq, he0, ↓reduceIte] at heq ⊢
      have hf1 := (hp.filter (fun t => t.isDown && t.death == e)).map (fun t => Y e - Y t.birth)
      have hf2 := (hp.filter (fun t => !t.isDown && t.birth == e)).map (fun t => Y t.death - Y e)
      rw [hf1.sum_eq, hf2.sum_eq]; exact heq

def mapTile (σ : Equiv.Perm Nat) (t : Tile) : Tile :=
  ⟨t.isDown, σ t.birth, σ t.death⟩

def mapF (σ : Equiv.Perm Nat) (F : List (Bool × Nat)) : List (Bool × Nat) :=
  F.map (fun p => (p.1, σ p.2))

lemma validLeaf_relabel {tiles : List Tile} {E : Nat} {Y : Nat → ℝ}
    (σ : Equiv.Perm Nat) (h0 : σ 0 = 0) (hhi : ∀ k, E < k → σ k = k)
    (hv : ValidLeaf tiles E Y) : ValidLeaf (tiles.map (mapTile σ)) E (Y ∘ σ.symm) := by
  have hle : ∀ k, k ≤ E → σ k ≤ E := by
    intro k hk
    by_contra hgt
    have hgt' : E < σ k := by omega
    have hfix : σ (σ k) = σ k := hhi (σ k) hgt'
    have heq : σ k = k := σ.injective hfix
    omega
  have hpos_k : ∀ k, 1 ≤ k → k ≤ E → 1 ≤ σ k ∧ σ k ≤ E := by
    intro k hk1 hk2
    refine ⟨?_, hle k hk2⟩
    by_contra h0'
    have h0'' : σ k = 0 := by omega
    have : k = 0 := σ.injective (h0''.trans h0.symm)
    omega
  have hsymm0 : σ.symm 0 = 0 := σ.symm_apply_eq.mpr h0.symm
  have hsymmE1 : σ.symm (E + 1) = E + 1 := σ.symm_apply_eq.mpr (hhi (E + 1) (by omega)).symm
  have hsymm_le : ∀ e, e ≤ E → σ.symm e ≤ E := by
    intro e he
    by_contra hgt
    have hfix : σ (σ.symm e) = σ.symm e := hhi (σ.symm e) (by omega)
    rw [Equiv.apply_symm_apply] at hfix; omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, hsymm0, hsymmE1]; exact hv.hL
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    simp only [mapTile, Function.comp_apply, Equiv.symm_apply_apply]
    exact hv.hpos u hu
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    have hbu := hv.hbnd u hu
    simp only [mapTile]
    refine ⟨hle u.birth hbu.1, ?_, fun hd => hpos_k u.death (hbu.2.2 hd).1 (hbu.2.2 hd).2⟩
    by_cases hud : u.death ≤ E
    · exact le_trans (hle u.death hud) (by omega)
    · have : u.death = E + 1 := by omega
      rw [this, hhi (E + 1) (by omega)]
  · rw [← pairwisePerf_iff_hperf]
    unfold PairwisePerf
    rw [List.pairwise_map]
    have hp0 : PairwisePerf tiles Y := (pairwisePerf_iff_hperf tiles Y).mpr hv.hperf
    refine hp0.imp ?_
    intro t1 t2 h hsame
    simp only [mapTile, Function.comp_apply, Equiv.symm_apply_apply] at hsame ⊢
    exact h hsame
  · intro e he
    have heq := hv.heq (σ.symm e) (hsymm_le e he)
    unfold eqVal at heq ⊢
    by_cases he0 : e = 0
    · subst he0
      simp only [hsymm0, beq_self_eq_true, ↓reduceIte, Function.comp_apply, hsymmE1] at heq ⊢
      rw [List.filter_map, List.map_map]
      have hfilt : ((fun t : Tile => !t.isDown && t.birth == 0) ∘ mapTile σ) =
          (fun t : Tile => !t.isDown && t.birth == 0) := by
        funext t; simp only [Function.comp_apply, mapTile]
        congr 1; exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact ⟨fun h => σ.injective (h.trans h0.symm), fun h => by rw [h, h0]⟩)
      rw [hfilt]
      have hmap : ((fun t : Tile => Y (σ.symm t.death) - Y 0) ∘ mapTile σ) =
          (fun t : Tile => Y t.death - Y 0) := by
        funext t; simp [mapTile]
      rw [hmap]; exact heq
    · have hse0 : σ.symm e ≠ 0 := fun h => he0 (by simpa [h0] using congrArg σ h)
      simp only [beq_iff_eq, he0, hse0, ↓reduceIte, Function.comp_apply] at heq ⊢
      rw [List.filter_map, List.filter_map, List.map_map, List.map_map]
      have hf1 : ((fun t : Tile => t.isDown && t.death == e) ∘ mapTile σ) =
          (fun t : Tile => t.isDown && t.death == σ.symm e) := by
        funext t; simp only [Function.comp_apply, mapTile]
        congr 1; exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact Equiv.apply_eq_iff_eq_symm_apply σ)
      have hf2 : ((fun t : Tile => !t.isDown && t.birth == e) ∘ mapTile σ) =
          (fun t : Tile => !t.isDown && t.birth == σ.symm e) := by
        funext t; simp only [Function.comp_apply, mapTile]
        congr 1; exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact Equiv.apply_eq_iff_eq_symm_apply σ)
      rw [hf1, hf2]
      have hm1 : ((fun t : Tile => Y (σ.symm e) - Y (σ.symm t.birth)) ∘ mapTile σ) =
          (fun t : Tile => Y (σ.symm e) - Y t.birth) := by
        funext t; simp [mapTile]
      have hm2 : ((fun t : Tile => Y (σ.symm t.death) - Y (σ.symm e)) ∘ mapTile σ) =
          (fun t : Tile => Y t.death - Y (σ.symm e)) := by
        funext t; simp [mapTile]
      rw [hm1, hm2]; exact heq

lemma hasSameTypeBirth_map_inj (f : Nat → Nat) (hf : Function.Injective f) (L : List (Bool × Nat)) :
    hasSameTypeBirth (L.map (fun p => (p.1, f p.2))) = hasSameTypeBirth L := by
  induction L with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | mk d b =>
      simp only [List.map_cons, hasSameTypeBirth, ih]
      congr 1
      rw [List.any_map]
      congr 1; funext q; cases q with
      | mk d' b' =>
        simp only [Function.comp_apply]
        congr 1; exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq]; exact hf.eq_iff)

structure RawStep where
  l : Nat
  r : Nat
  mOut : Nat

inductive ValidRawSeq (targetN : Nat) :
    List (Bool × Nat) → List Tile → Nat → Nat → (Nat → ℝ) → List RawStep → Prop where
  | done (dLast : Bool) (bLast E : Nat) (closed : List Tile) (Y : Nat → ℝ)
      (hleaf : ValidLeaf (⟨dLast, bLast, E + 1⟩ :: closed) E Y) :
      ValidRawSeq targetN [(dLast, bLast)] closed targetN E Y []
  | step (F : List (Bool × Nat)) (closed : List Tile) (nCur E : Nat) (Y : Nat → ℝ)
      (s : RawStep) (rest : List RawStep) (sDown eDown : Bool) (bFirst bLast : Nat)
      (hF : 2 ≤ F.length) (hlr : s.l ≤ s.r) (hr : s.r < F.length)
      (hnotU : ∀ x, (F.drop s.l).take (s.r - s.l + 1) ≠ [(false, x)])
      (hnodup : hasSameTypeBirth ((F.drop s.l).take (s.r - s.l + 1)) = false)
      (hhead : ((F.drop s.l).take (s.r - s.l + 1)).head? = some (sDown, bFirst))
      (hlast : ((F.drop s.l).take (s.r - s.l + 1)).getLast? = some (eDown, bLast))
      (hm_min : minM sDown eDown ≤ s.mOut)
      (hm_par : (s.mOut - minM sDown eDown) % 2 = 0)
      (hm_le : nCur + s.mOut ≤ targetN)
      (hnext : ValidRawSeq targetN
        (F.take s.l ++ mkNewF sDown (E + 1) s.mOut ++ F.drop (s.r + 1))
        (prependDead (E + 1) ((F.drop s.l).take (s.r - s.l + 1)) closed)
        (nCur + s.mOut) (E + 1) Y rest) :
      ValidRawSeq targetN F closed nCur E Y (s :: rest)

lemma validRawSeq_map_perm {targetN : Nat} {F : List (Bool × Nat)} {closed : List Tile}
    {nCur E : Nat} {Y : Nat → ℝ} {ops : List RawStep}
    (hv : ValidRawSeq targetN F closed nCur E Y ops) :
    ∀ (σ : Equiv.Perm Nat) (closed' : List Tile),
      σ 0 = 0 → (∀ k, E < k → σ k = k) →
      closed'.Perm (closed.map (mapTile σ)) →
      ValidRawSeq targetN (mapF σ F) closed' nCur E (Y ∘ σ.symm) ops := by
  induction hv with
  | done dLast bLast E closed Y hleaf =>
    intro σ closed' h0 hhi hperm
    simp only [mapF, List.map_cons, List.map_nil]
    apply ValidRawSeq.done
    have hrel := validLeaf_relabel σ h0 hhi hleaf
    have hp : (⟨dLast, σ bLast, E + 1⟩ :: closed').Perm
        ((⟨dLast, bLast, E + 1⟩ :: closed).map (mapTile σ)) := by
      simp only [List.map_cons, mapTile, hhi (E + 1) (by omega)]
      exact List.Perm.cons _ hperm
    exact validLeaf_perm hp hrel
  | step F closed nCur E Y s rest sDown eDown bFirst bLast
      hF hlr hr hnotU hnodup hhead hlast hm_min hm_par hm_le hnext ih =>
    intro σ closed' h0 hhi hperm
    have hdead_map : ((mapF σ F).drop s.l).take (s.r - s.l + 1) =
        mapF σ ((F.drop s.l).take (s.r - s.l + 1)) := by
      simp only [mapF, ← List.map_drop, ← List.map_take]
    refine ValidRawSeq.step (mapF σ F) closed' nCur E (Y ∘ σ.symm) s rest sDown eDown
      (σ bFirst) (σ bLast) (by simpa [mapF] using hF) hlr (by simpa [mapF] using hr) ?_ ?_ ?_ ?_
      hm_min hm_par hm_le ?_
    · intro x hx
      rw [hdead_map] at hx
      cases hd : (F.drop s.l).take (s.r - s.l + 1) with
      | nil => simp [hd, mapF] at hx
      | cons a as =>
        cases as with
        | nil =>
          simp only [hd, mapF, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hx
          cases a with
          | mk da ba =>
            simp only at hx
            exact hnotU ba (by rw [hd, hx.1])
        | cons b bs => simp [hd, mapF] at hx
    · rw [hdead_map]
      exact (hasSameTypeBirth_map_inj σ σ.injective _).trans hnodup
    · rw [hdead_map, mapF, List.head?_map, hhead]; rfl
    · rw [hdead_map, mapF, List.getLast?_map, hlast]; rfl
    · have hF2 : (mapF σ F).take s.l ++ mkNewF sDown (E + 1) s.mOut ++ (mapF σ F).drop (s.r + 1) =
          mapF σ (F.take s.l ++ mkNewF sDown (E + 1) s.mOut ++ F.drop (s.r + 1)) := by
        simp only [mapF, List.map_append, ← List.map_take, ← List.map_drop, mkNewF_map_snd,
          hhi (E + 1) (by omega)]
      rw [hF2]
      apply ih σ _ h0 (fun k hk => hhi k (by omega))
      rw [hdead_map, prependDead_eq, prependDead_eq, List.map_append, List.map_map, mapF, List.map_map]
      have hmap_eq : (fun p : Bool × Nat => (⟨p.1, p.2, E + 1⟩ : Tile)) ∘ (fun p => (p.1, σ p.2)) =
          mapTile σ ∘ (fun p : Bool × Nat => ⟨p.1, p.2, E + 1⟩) := by
        funext p; simp [mapTile, hhi (E + 1) (by omega)]
      rw [hmap_eq]
      exact List.Perm.append (List.Perm.refl _) hperm

lemma slice_disjoint_left {α : Type*} (F : List α) (l1 r1 l2 r2 : Nat)
    (mid : List α) (hl1 : l1 ≤ F.length) (hl2r2 : l2 ≤ r2) (h : r2 < l1) :
    ((F.take l1 ++ mid ++ F.drop (r1 + 1)).drop l2).take (r2 - l2 + 1) =
      (F.drop l2).take (r2 - l2 + 1) := by
  have h1 : (F.take l1 ++ mid ++ F.drop (r1 + 1)).drop l2 =
      (F.take l1).drop l2 ++ (mid ++ F.drop (r1 + 1)) := by
    rw [List.append_assoc, List.drop_append_of_le_length]
    simp only [List.length_take]; omega
  rw [h1, List.take_append_of_le_length]
  · rw [List.drop_take, List.take_take]
    have hmin : min (r2 - l2 + 1) (l1 - l2) = r2 - l2 + 1 := by omega
    rw [hmin]
  · simp only [List.length_drop, List.length_take]; omega

lemma slice_disjoint_right {α : Type*} (F : List α) (l1 r1 l2 r2 : Nat)
    (mid : List α) (hl1r1 : l1 ≤ r1) (hl2r2 : l2 ≤ r2) (h : r2 < l1) (hr1 : r1 < F.length) :
    ((F.take l2 ++ mid ++ F.drop (r2 + 1)).drop (l1 + mid.length - (r2 - l2 + 1))).take (r1 - l1 + 1) =
      (F.drop l1).take (r1 - l1 + 1) := by
  have hlen : (F.take l2 ++ mid).length = l2 + mid.length := by
    simp only [List.length_append, List.length_take]; omega
  have hge : (F.take l2 ++ mid).length ≤ l1 + mid.length - (r2 - l2 + 1) := by rw [hlen]; omega
  rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append, hlen, List.drop_drop]
  have hidx : r2 + 1 + (l1 + mid.length - (r2 - l2 + 1) - (l2 + mid.length)) = l1 := by omega
  rw [hidx]

lemma frontier_swap_eq {α : Type*} (F mid1 mid2 : List α) (l1 r1 l2 r2 : Nat)
    (hl1r1 : l1 ≤ r1) (hr1 : r1 < F.length) (hl2r2 : l2 ≤ r2) (h : r2 < l1) :
    let F1 := F.take l1 ++ mid1 ++ F.drop (r1 + 1)
    let F2 := F1.take l2 ++ mid2 ++ F1.drop (r2 + 1)
    let G1 := F.take l2 ++ mid2 ++ F.drop (r2 + 1)
    let l1' := l1 + mid2.length - (r2 - l2 + 1)
    let r1' := r1 + mid2.length - (r2 - l2 + 1)
    let G2 := G1.take l1' ++ mid1 ++ G1.drop (r1' + 1)
    G2 = F2 := by
  dsimp only
  set p1 := F.take l2
  set p2 := (F.drop (r2 + 1)).take (l1 - (r2 + 1))
  set p3 := F.drop (r1 + 1)
  have hF1_take : (F.take l1 ++ mid1 ++ F.drop (r1 + 1)).take l2 = p1 := by
    rw [List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take]
    simp [p1, Nat.min_eq_left (by omega : l2 ≤ l1)]
  have hF1_drop : (F.take l1 ++ mid1 ++ F.drop (r1 + 1)).drop (r2 + 1) =
      p2 ++ mid1 ++ p3 := by
    rw [List.append_assoc, List.drop_append_of_le_length (by simp; omega), List.drop_take, List.append_assoc]
  have hG1_len : (p1 ++ mid2).length = l2 + mid2.length := by
    simp [p1]; omega
  have hG1_take : (p1 ++ mid2 ++ F.drop (r2 + 1)).take (l1 + mid2.length - (r2 - l2 + 1)) =
      p1 ++ mid2 ++ p2 := by
    rw [List.take_append, List.take_of_length_le (by rw [hG1_len]; omega), hG1_len]
    have hsub : l1 + mid2.length - (r2 - l2 + 1) - (l2 + mid2.length) = l1 - (r2 + 1) := by omega
    rw [hsub]
  have hG1_drop : (p1 ++ mid2 ++ F.drop (r2 + 1)).drop (r1 + mid2.length - (r2 - l2 + 1) + 1) = p3 := by
    have hge : (p1 ++ mid2).length ≤ r1 + mid2.length - (r2 - l2 + 1) + 1 := by rw [hG1_len]; omega
    rw [List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append, hG1_len, List.drop_drop]
    have hadd : r2 + 1 + (r1 + mid2.length - (r2 - l2 + 1) + 1 - (l2 + mid2.length)) = r1 + 1 := by omega
    rw [hadd]
  rw [hF1_take, hF1_drop, hG1_take, hG1_drop]
  simp only [List.append_assoc]

lemma validRawSeq_cons_inv {targetN : Nat} {F : List (Bool × Nat)} {closed : List Tile}
    {nCur E : Nat} {Y : Nat → ℝ} {s : RawStep} {rest : List RawStep}
    (hv : ValidRawSeq targetN F closed nCur E Y (s :: rest)) :
    ∃ sDown eDown bFirst bLast,
      2 ≤ F.length ∧ s.l ≤ s.r ∧ s.r < F.length ∧
      (∀ x, (F.drop s.l).take (s.r - s.l + 1) ≠ [(false, x)]) ∧
      hasSameTypeBirth ((F.drop s.l).take (s.r - s.l + 1)) = false ∧
      ((F.drop s.l).take (s.r - s.l + 1)).head? = some (sDown, bFirst) ∧
      ((F.drop s.l).take (s.r - s.l + 1)).getLast? = some (eDown, bLast) ∧
      minM sDown eDown ≤ s.mOut ∧
      (s.mOut - minM sDown eDown) % 2 = 0 ∧
      nCur + s.mOut ≤ targetN ∧
      ValidRawSeq targetN
        (F.take s.l ++ mkNewF sDown (E + 1) s.mOut ++ F.drop (s.r + 1))
        (prependDead (E + 1) ((F.drop s.l).take (s.r - s.l + 1)) closed)
        (nCur + s.mOut) (E + 1) Y rest := by
  cases hv with
  | step _ _ _ _ _ _ _ sDown eDown bFirst bLast hF hlr hr hnotU hnodup hhead hlast hm_min hm_par hm_le hnext =>
    exact ⟨sDown, eDown, bFirst, bLast, hF, hlr, hr, hnotU, hnodup, hhead, hlast, hm_min, hm_par, hm_le, hnext⟩

/-- Swap two consecutive independent steps when s2.r < s1.l. -/
lemma validRawSeq_swap {targetN : Nat} {F : List (Bool × Nat)} {closed : List Tile}
    {nCur E : Nat} {Y : Nat → ℝ} {s1 s2 : RawStep} {rest : List RawStep}
    (hF_le : ∀ p ∈ F, p.2 ≤ E)
    (hC_le : ∀ t ∈ closed, t.birth ≤ E ∧ t.death ≤ E)
    (hv : ValidRawSeq targetN F closed nCur E Y (s1 :: s2 :: rest))
    (hdisj : s2.r < s1.l) :
    let s1' : RawStep := ⟨s1.l + s2.mOut - (s2.r - s2.l + 1), s1.r + s2.mOut - (s2.r - s2.l + 1), s1.mOut⟩
    ValidRawSeq targetN F closed nCur E (Y ∘ (Equiv.swap (E + 1) (E + 2)).symm) (s2 :: s1' :: rest) := by
  obtain ⟨sDown1, eDown1, bF1, bL1, hF, hlr1, hr1, hnotU1, hnodup1, hhead1, hlast1,
    hm1_min, hm1_par, hm1_le, hnext1⟩ := validRawSeq_cons_inv hv
  obtain ⟨sDown2, eDown2, bF2, bL2, hF1_len, hlr2, hr2, hnotU2, hnodup2, hhead2, hlast2,
    hm2_min, hm2_par, hm2_le, hnext2⟩ := validRawSeq_cons_inv hnext1
  dsimp only
  set d1 := s1.r - s1.l + 1
  set d2 := s2.r - s2.l + 1
  set s1' : RawStep := ⟨s1.l + s2.mOut - d2, s1.r + s2.mOut - d2, s1.mOut⟩
  set σ : Equiv.Perm Nat := Equiv.swap (E + 1) (E + 2)
  have hd2_eq : ((F.take s1.l ++ mkNewF sDown1 (E + 1) s1.mOut ++ F.drop (s1.r + 1)).drop s2.l).take d2 =
      (F.drop s2.l).take d2 :=
    slice_disjoint_left F s1.l s1.r s2.l s2.r _ (by omega) hlr2 hdisj
  rw [hd2_eq] at hnotU2 hnodup2 hhead2 hlast2
  have hm1_pos : 1 ≤ s1.mOut := by
    have : 1 ≤ minM sDown1 eDown1 := by unfold minM; split_ifs <;> omega
    omega
  have hm2_pos : 1 ≤ s2.mOut := by
    have : 1 ≤ minM sDown2 eDown2 := by unfold minM; split_ifs <;> omega
    omega
  set G1 := F.take s2.l ++ mkNewF sDown2 (E + 1) s2.mOut ++ F.drop (s2.r + 1)
  have hG1_len : G1.length = F.length - d2 + s2.mOut := by
    simp only [G1, List.length_append, List.length_take, List.length_drop, mkNewF_length]
    omega
  have hr2_F : s2.r < F.length := by omega
  have hlr1' : s1'.l ≤ s1'.r := by dsimp [s1']; omega
  have hr1'_G1 : s1'.r < G1.length := by rw [hG1_len]; dsimp [s1']; omega
  have hG1_ge2 : 2 ≤ G1.length := by rw [hG1_len]; omega
  have hsub1' : s1'.r - s1'.l + 1 = d1 := by dsimp [s1', d1]; omega
  have hd1_eq : (G1.drop s1'.l).take (s1'.r - s1'.l + 1) = (F.drop s1.l).take d1 := by
    rw [hsub1']
    have := slice_disjoint_right F s1.l s1.r s2.l s2.r (mkNewF sDown2 (E + 1) s2.mOut) hlr1 hlr2 hdisj hr1
    simpa [G1, mkNewF_length, s1', d2, d1] using this
  refine ValidRawSeq.step F closed nCur E (Y ∘ σ.symm) s2 (s1' :: rest) sDown2 eDown2 bF2 bL2
    hF hlr2 hr2_F hnotU2 hnodup2 hhead2 hlast2 hm2_min hm2_par (by omega) ?_
  refine ValidRawSeq.step G1 (prependDead (E + 1) ((F.drop s2.l).take d2) closed)
    (nCur + s2.mOut) (E + 1) (Y ∘ σ.symm) s1' rest sDown1 eDown1 bF1 bL1
    hG1_ge2 hlr1' hr1'_G1 (by rw [hd1_eq]; exact hnotU1) (by rw [hd1_eq]; exact hnodup1)
    (by rw [hd1_eq]; exact hhead1) (by rw [hd1_eq]; exact hlast1)
    hm1_min hm1_par (by dsimp [s1']; omega) ?_
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hσhi : ∀ k, E + 2 < k → σ k = k := fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hσ1 : σ (E + 1) = E + 2 := Equiv.swap_apply_left _ _
  have hσ2 : σ (E + 2) = E + 1 := Equiv.swap_apply_right _ _
  have hσ_le : ∀ k ≤ E, σ k = k := fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have hmap_F : mapF σ F = F := by
    unfold mapF
    calc F.map (fun p => (p.1, σ p.2)) = F.map id :=
          List.map_congr_left (fun p hp => by simp [hσ_le p.2 (hF_le p hp)])
      _ = F := List.map_id F
  have hmap_closed : closed.map (mapTile σ) = closed := by
    calc closed.map (mapTile σ) = closed.map id :=
          List.map_congr_left (fun t ht => by
            have hb := hC_le t ht; simp [mapTile, hσ_le t.birth hb.1, hσ_le t.death hb.2])
      _ = closed := List.map_id closed
  have hF2_eq :
      G1.take s1'.l ++ mkNewF sDown1 (E + 2) s1.mOut ++ G1.drop (s1'.r + 1) =
      mapF σ ((F.take s1.l ++ mkNewF sDown1 (E + 1) s1.mOut ++ F.drop (s1.r + 1)).take s2.l ++
        mkNewF sDown2 (E + 2) s2.mOut ++
        (F.take s1.l ++ mkNewF sDown1 (E + 1) s1.mOut ++ F.drop (s1.r + 1)).drop (s2.r + 1)) := by
    simp only [mapF, List.map_append, List.map_take, List.map_drop, mkNewF_map_snd, hσ1, hσ2]
    have hF_id : List.map (fun p : Bool × Nat => (p.1, σ p.2)) F = F := hmap_F
    rw [hF_id]
    have hfsw := frontier_swap_eq F (mkNewF sDown1 (E + 2) s1.mOut) (mkNewF sDown2 (E + 1) s2.mOut)
      s1.l s1.r s2.l s2.r hlr1 hr1 hlr2 hdisj
    simpa [G1, s1', d2, mkNewF_length] using hfsw
  have hdead1_mem : ∀ p ∈ (F.drop s1.l).take d1, p.2 ≤ E :=
    fun p hp => hF_le p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  have hdead2_mem : ∀ p ∈ (F.drop s2.l).take d2, p.2 ≤ E :=
    fun p hp => hF_le p (List.mem_of_mem_drop (List.mem_of_mem_take hp))
  have hC_perm :
      (prependDead (E + 2) ((G1.drop s1'.l).take (s1'.r - s1'.l + 1))
        (prependDead (E + 1) ((F.drop s2.l).take d2) closed)).Perm
      ((prependDead (E + 2) (((F.take s1.l ++ mkNewF sDown1 (E + 1) s1.mOut ++ F.drop (s1.r + 1)).drop s2.l).take d2)
        (prependDead (E + 1) ((F.drop s1.l).take d1) closed)).map (mapTile σ)) := by
    rw [hd1_eq, hd2_eq, prependDead_eq, prependDead_eq, prependDead_eq, prependDead_eq]
    rw [List.map_append, List.map_append, List.map_map, List.map_map, hmap_closed]
    have hm1 : ((F.drop s1.l).take d1).map (mapTile σ ∘ fun p : Bool × Nat => ⟨p.1, p.2, E + 1⟩) =
        ((F.drop s1.l).take d1).map (fun p : Bool × Nat => ⟨p.1, p.2, E + 2⟩) :=
      List.map_congr_left (fun p hp => by simp [mapTile, hσ_le p.2 (hdead1_mem p hp), hσ1])
    have hm2 : ((F.drop s2.l).take d2).map (mapTile σ ∘ fun p : Bool × Nat => ⟨p.1, p.2, E + 2⟩) =
        ((F.drop s2.l).take d2).map (fun p : Bool × Nat => ⟨p.1, p.2, E + 1⟩) :=
      List.map_congr_left (fun p hp => by simp [mapTile, hσ_le p.2 (hdead2_mem p hp), hσ2])
    rw [hm1, hm2]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append List.perm_append_comm (List.Perm.refl _)
  have hncur : nCur + s2.mOut + s1.mOut = nCur + s1.mOut + s2.mOut := by omega
  rw [hF2_eq, hncur]
  exact validRawSeq_map_perm hnext2 σ _ hσ0 hσhi hC_perm

/-- Well-foundedness of lexicographic order on Nat-lists of fixed length k. -/
lemma wf_lex_fixed (k : Nat) :
    WellFounded (fun (a b : {xs : List Nat // xs.length = k}) => List.Lex (· < ·) a.1 b.1) := by
  induction k with
  | zero =>
    constructor; intro a
    constructor; intro b hb
    have ha : a.1 = [] := List.eq_nil_of_length_eq_zero a.2
    have hb' : b.1 = [] := List.eq_nil_of_length_eq_zero b.2
    rw [ha, hb'] at hb; cases hb
  | succ k' ih =>
    let f : {xs : List Nat // xs.length = k' + 1} → Nat × {xs : List Nat // xs.length = k'} :=
      fun a => (a.1.head (by intro h; have := a.2; simp [h] at this),
                ⟨a.1.tail, by have := a.2; simp [List.length_tail, this]⟩)
    have hwf := InvImage.wf f (WellFounded.prod_lex Nat.lt_wfRel.wf ih)
    refine Subrelation.wf ?_ hwf
    rintro ⟨al, ha⟩ ⟨bl, hb⟩ hab
    cases al with
    | nil => simp at ha
    | cons xa xsa =>
      cases bl with
      | nil => simp at hb
      | cons xb xsb =>
        simp only [InvImage, f, List.head_cons, List.tail_cons]
        cases hab with
        | rel hlt => exact Prod.Lex.left _ _ hlt
        | cons htail => exact Prod.Lex.right _ htail

/-- Check if an adjacent out-of-order pair exists in ops; if not, build ValidTrace! -/
def isCanonical (minR : Nat) : List RawStep → Prop
  | [] => True
  | s :: rest => minR ≤ s.r ∧ isCanonical s.l rest

lemma validRawSeq_of_canonical {targetN : Nat} {F : List (Bool × Nat)} {closed : List Tile}
    {nCur E minR : Nat} {Y : Nat → ℝ} {ops : List RawStep}
    (hv : ValidRawSeq targetN F closed nCur E Y ops)
    (hcan : isCanonical minR ops) :
    ValidTrace targetN F closed nCur E minR Y := by
  induction hv generalizing minR with
  | done dLast bLast E closed Y hleaf =>
    exact ValidTrace.done dLast bLast E minR closed Y hleaf
  | step F closed nCur E Y s rest sDown eDown bFirst bLast
      hF hlr hr hnotU hnodup hhead hlast hm_min hm_par hm_le hnext ih =>
    exact ValidTrace.step F closed nCur E minR s.l s.r s.mOut sDown eDown bFirst bLast Y
      hF hlr hr hcan.1 (hnotU bFirst) hnodup hhead hlast hm_min hm_par hm_le (ih hcan.2)

/-- If not canonical from minR = 0, find an adjacent pair to swap decreasing `ops.map (·.l)` lexicographically! -/
lemma validRawSeq_reduce_step {targetN : Nat} {F : List (Bool × Nat)} {closed : List Tile}
    {nCur E : Nat} {Y : Nat → ℝ} {ops : List RawStep}
    (hF_le : ∀ p ∈ F, p.2 ≤ E)
    (hC_le : ∀ t ∈ closed, t.birth ≤ E ∧ t.death ≤ E)
    (hv : ValidRawSeq targetN F closed nCur E Y ops)
    (hnot : ¬ isCanonical 0 ops) :
    ∃ (Y' : Nat → ℝ) (ops' : List RawStep),
      ops'.length = ops.length ∧
      List.Lex (· < ·) (ops'.map (·.l)) (ops.map (·.l)) ∧
      ValidRawSeq targetN F closed nCur E Y' ops' := by
  induction hv with
  | done => exact absurd trivial hnot
  | step F closed nCur E Y s1 rest sDown1 eDown1 bF1 bL1
      hF hlr1 hr1 hnotU1 hnodup1 hhead1 hlast1 hm1_min hm1_par hm1_le hnext1 ih =>
    cases rest with
    | nil =>
      exfalso; apply hnot; exact ⟨Nat.zero_le _, trivial⟩
    | cons s2 rest2 =>
      by_cases hlt : s2.r < s1.l
      · -- Swap s1 and s2 right here!
        set s1' : RawStep := ⟨s1.l + s2.mOut - (s2.r - s2.l + 1), s1.r + s2.mOut - (s2.r - s2.l + 1), s1.mOut⟩
        have hsw := validRawSeq_swap hF_le hC_le
          (ValidRawSeq.step F closed nCur E Y s1 (s2 :: rest2) sDown1 eDown1 bF1 bL1
            hF hlr1 hr1 hnotU1 hnodup1 hhead1 hlast1 hm1_min hm1_par hm1_le hnext1) hlt
        refine ⟨Y ∘ (Equiv.swap (E + 1) (E + 2)).symm, s2 :: s1' :: rest2, rfl, ?_, hsw⟩
        obtain ⟨_, _, _, _, _, hlr2, _⟩ := validRawSeq_cons_inv hnext1
        exact List.Lex.rel (by omega : s2.l < s1.l)
      · have hnot2 : ¬ isCanonical 0 (s2 :: rest2) := by
          intro hc2
          apply hnot
          exact ⟨Nat.zero_le _, by omega, hc2.2⟩
        have hF1_le : ∀ p ∈ F.take s1.l ++ mkNewF sDown1 (E + 1) s1.mOut ++ F.drop (s1.r + 1), p.2 ≤ E + 1 := by
          intro p hp
          simp only [List.mem_append] at hp
          rcases hp with (hp | hp) | hp
          · exact Nat.le_succ_of_le (hF_le p (List.mem_of_mem_take hp))
          · rw [mem_mkNewF_snd hp]
          · exact Nat.le_succ_of_le (hF_le p (List.mem_of_mem_drop hp))
        have hC1_le : ∀ t ∈ prependDead (E + 1) ((F.drop s1.l).take (s1.r - s1.l + 1)) closed,
            t.birth ≤ E + 1 ∧ t.death ≤ E + 1 := by
          intro t ht
          rw [prependDead_eq, List.mem_append] at ht
          rcases ht with ht | ht
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
            exact ⟨Nat.le_succ_of_le (hF_le p (List.mem_of_mem_drop (List.mem_of_mem_take hp))), le_rfl⟩
          · exact ⟨Nat.le_succ_of_le (hC_le t ht).1, Nat.le_succ_of_le (hC_le t ht).2⟩
        obtain ⟨Y', ops', hlen', hlex', hv'⟩ := ih hF1_le hC1_le hnot2
        refine ⟨Y', s1 :: ops', by simp [hlen'], List.Lex.cons hlex', ?_⟩
        exact ValidRawSeq.step F closed nCur E Y' s1 ops' sDown1 eDown1 bF1 bL1
          hF hlr1 hr1 hnotU1 hnodup1 hhead1 hlast1 hm1_min hm1_par hm1_le hv'

/-- Any valid unordered rewrite sequence can be normalized into a canonical ValidTrace! -/
theorem validRawSeq_to_validTrace {targetN : Nat} {F : List (Bool × Nat)} {closed : List Tile}
    {nCur E : Nat} {Y : Nat → ℝ} {ops : List RawStep}
    (hF_le : ∀ p ∈ F, p.2 ≤ E)
    (hC_le : ∀ t ∈ closed, t.birth ≤ E ∧ t.death ≤ E)
    (hv : ValidRawSeq targetN F closed nCur E Y ops) :
    ∃ Y' : Nat → ℝ, ValidTrace targetN F closed nCur E 0 Y' := by
  let k := ops.length
  let key : {xs : List Nat // xs.length = k} := ⟨ops.map (·.l), by simp [k]⟩
  have hmain : ∀ (a : {xs : List Nat // xs.length = k}),
      ∀ (Y0 : Nat → ℝ) (ops0 : List RawStep),
        ops0.map (·.l) = a.1 → ValidRawSeq targetN F closed nCur E Y0 ops0 →
        ∃ Y' : Nat → ℝ, ValidTrace targetN F closed nCur E 0 Y' := by
    intro a
    refine (wf_lex_fixed k).induction (C := fun a =>
      ∀ (Y0 : Nat → ℝ) (ops0 : List RawStep),
        ops0.map (·.l) = a.1 → ValidRawSeq targetN F closed nCur E Y0 ops0 →
        ∃ Y' : Nat → ℝ, ValidTrace targetN F closed nCur E 0 Y') a ?_
    intro a ih Y0 ops0 hmap hv0
    by_cases hcan : isCanonical 0 ops0
    · exact ⟨Y0, validRawSeq_of_canonical hv0 hcan⟩
    · obtain ⟨Y1, ops1, hlen1, hlex1, hv1⟩ := validRawSeq_reduce_step hF_le hC_le hv0 hcan
      let a1 : {xs : List Nat // xs.length = k} :=
        ⟨ops1.map RawStep.l, by rw [List.length_map, hlen1, ← List.length_map (f := RawStep.l), hmap, a.2]⟩
      have ha1 : List.Lex (· < ·) a1.1 a.1 := by simpa [a1, hmap] using hlex1
      exact ih a1 ha1 Y1 ops1 rfl hv1
  exact hmain key Y ops rfl hv


-- Part 3B-2: Oblique Dissection -> Horizontal Slicing -> ValidRawSeq
-- ============================================================

def obOuter (L : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ L}

def obTile {n : ℕ} (a b : Fin n → ℝ) (d : Fin n → ℤ) (i : Fin n) : Set (ℝ × ℝ) :=
  if 0 < d i then
    {p : ℝ × ℝ | a i ≤ p.1 ∧ b i ≤ p.2 ∧ p.1 + p.2 ≤ a i + b i + (d i : ℝ)}
  else
    {p : ℝ × ℝ | p.1 ≤ a i ∧ p.2 ≤ b i ∧ a i + b i + (d i : ℝ) ≤ p.1 + p.2}

structure ObliqueDissection (n : ℕ) where
  L : ℝ
  hL : 0 < L
  a : Fin n → ℝ
  b : Fin n → ℝ
  d : Fin n → ℤ
  hd_nz : ∀ i, d i ≠ 0
  hd_inj : Function.Injective d
  hcover : (⋃ i, obTile a b d i) = obOuter L
  hdisj : ∀ i j, i ≠ j → Disjoint (interior (obTile a b d i)) (interior (obTile a b d j))

namespace ObliqueDissection

variable {n : ℕ} (D : ObliqueDissection n)

def isDown (i : Fin n) : Bool := decide (D.d i < 0)

noncomputable def side (i : Fin n) : ℝ := |(D.d i : ℝ)|

lemma side_pos (i : Fin n) : 0 < D.side i := by
  unfold side
  exact abs_pos.mpr (by exact_mod_cast D.hd_nz i)

lemma d_eq_signed (i : Fin n) :
    (D.d i : ℝ) = if D.isDown i then -D.side i else D.side i := by
  unfold isDown side
  by_cases h : D.d i < 0
  · have h' : (D.d i : ℝ) < 0 := by exact_mod_cast h
    simp [h, abs_of_neg h']
  · have h' : 0 < (D.d i : ℝ) := by
      have hne := D.hd_nz i
      exact_mod_cast (show 0 < D.d i by omega)
    simp [h, abs_of_pos h']

noncomputable def yLo (i : Fin n) : ℝ :=
  if D.isDown i then D.b i - D.side i else D.b i

noncomputable def yHi (i : Fin n) : ℝ :=
  if D.isDown i then D.b i else D.b i + D.side i

lemma yHi_sub_yLo (i : Fin n) : D.yHi i - D.yLo i = D.side i := by
  unfold yHi yLo; split_ifs <;> ring

lemma yLo_lt_yHi (i : Fin n) : D.yLo i < D.yHi i := by
  have := D.side_pos i; linarith [D.yHi_sub_yLo i]

noncomputable def xL (i : Fin n) (y : ℝ) : ℝ :=
  if D.isDown i then D.a i - (y - D.yLo i) else D.a i

noncomputable def xR (i : Fin n) (y : ℝ) : ℝ :=
  if D.isDown i then D.a i else D.a i + (D.yHi i - y)

lemma xR_sub_xL (i : Fin n) (y : ℝ) :
    D.xR i y - D.xL i y = if D.isDown i then y - D.yLo i else D.yHi i - y := by
  unfold xR xL; split_ifs <;> ring

lemma xL_lt_xR {i : Fin n} {y : ℝ} (h1 : D.yLo i < y) (h2 : y < D.yHi i) :
    D.xL i y < D.xR i y := by
  have := D.xR_sub_xL i y
  split_ifs at this <;> linarith

lemma mem_obTile_iff (i : Fin n) (p : ℝ × ℝ) :
    p ∈ obTile D.a D.b D.d i ↔
      D.yLo i ≤ p.2 ∧ p.2 ≤ D.yHi i ∧ D.xL i p.2 ≤ p.1 ∧ p.1 ≤ D.xR i p.2 := by
  have hds := D.d_eq_signed i
  have hsp := D.side_pos i
  unfold isDown at hds
  unfold obTile xL xR
  unfold yLo yHi isDown
  by_cases hneg : D.d i < 0
  · have hnotpos : ¬ (0 < D.d i) := by omega
    simp only [if_neg hnotpos, hneg, decide_true, ↓reduceIte, Set.mem_ofPred_eq] at hds ⊢
    constructor
    · rintro ⟨hx, hy, hxy⟩; refine ⟨by linarith, hy, by linarith, hx⟩
    · rintro ⟨_, hy, hxl, hxr⟩; exact ⟨hxr, hy, by linarith⟩
  · have hpos : 0 < D.d i := by have := D.hd_nz i; omega
    simp only [if_pos hpos, hneg, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred_eq] at hds ⊢
    constructor
    · rintro ⟨hx, hy, hxy⟩; refine ⟨hy, by linarith, hx, by linarith⟩
    · rintro ⟨hy, _, hxl, hxr⟩; exact ⟨hxl, hy, by linarith⟩

lemma mem_interior_obTile_iff (i : Fin n) (p : ℝ × ℝ) :
    p ∈ interior (obTile D.a D.b D.d i) ↔
      D.yLo i < p.2 ∧ p.2 < D.yHi i ∧ D.xL i p.2 < p.1 ∧ p.1 < D.xR i p.2 := by
  let U : Set (ℝ × ℝ) := {q : ℝ × ℝ | D.yLo i < q.2 ∧ q.2 < D.yHi i ∧ D.xL i q.2 < q.1 ∧ q.1 < D.xR i q.2}
  have hU_open : IsOpen U := by
    have hcxL : Continuous (fun q : ℝ × ℝ => D.xL i q.2) := by
      unfold xL; split_ifs <;> fun_prop
    have hcxR : Continuous (fun q : ℝ × ℝ => D.xR i q.2) := by
      unfold xR; split_ifs <;> fun_prop
    exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
      ((isOpen_lt hcxL continuous_fst).inter (isOpen_lt continuous_fst hcxR)))
  constructor
  · intro hp
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp
    obtain ⟨ε, hε, hball⟩ := hp
    have hmem : ∀ dx dy : ℝ, |dx| < ε → |dy| < ε →
        (p.1 + dx, p.2 + dy) ∈ obTile D.a D.b D.d i := by
      intro dx dy hdx hdy
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor <;> simp [Real.dist_eq, hdx, hdy]
    have h0 := (D.mem_obTile_iff i p).mp (by simpa using hmem 0 0 (by simpa using hε) (by simpa using hε))
    have h1 := (D.mem_obTile_iff i (p.1, p.2 - ε / 2)).mp
      (by simpa [sub_eq_add_neg] using hmem 0 (-(ε / 2)) (by simpa using hε) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith))
    have h2 := (D.mem_obTile_iff i (p.1, p.2 + ε / 2)).mp
      (by simpa using hmem 0 (ε / 2) (by simpa using hε) (by rw [abs_of_pos (half_pos hε)]; linarith))
    have h3 := (D.mem_obTile_iff i (p.1 - ε / 2, p.2)).mp
      (by simpa [sub_eq_add_neg] using hmem (-(ε / 2)) 0 (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith) (by simpa using hε))
    have h4 := (D.mem_obTile_iff i (p.1 + ε / 2, p.2)).mp
      (by simpa using hmem (ε / 2) 0 (by rw [abs_of_pos (half_pos hε)]; linarith) (by simpa using hε))
    exact ⟨by linarith [h1.1], by linarith [h2.2.1], by linarith [h3.2.2.1], by linarith [h4.2.2.2]⟩
  · intro hp
    have hsub : U ⊆ obTile D.a D.b D.d i := fun q hq =>
      (D.mem_obTile_iff i q).mpr ⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩
    exact interior_maximal hsub hU_open hp

lemma obTile_subset_outer (i : Fin n) : obTile D.a D.b D.d i ⊆ obOuter D.L := by
  rw [← D.hcover]; exact Set.subset_iUnion _ i

lemma yLo_nonneg_and_yHi_le_L (i : Fin n) : 0 ≤ D.yLo i ∧ D.yHi i ≤ D.L := by
  have hmid_lo : (D.xL i (D.yLo i), D.yLo i) ∈ obTile D.a D.b D.d i := by
    rw [D.mem_obTile_iff]
    refine ⟨le_rfl, (D.yLo_lt_yHi i).le, le_rfl, ?_⟩
    have := D.xR_sub_xL i (D.yLo i); split_ifs at this <;> linarith [D.yLo_lt_yHi i]
  have hmid_hi : (D.xL i (D.yHi i), D.yHi i) ∈ obTile D.a D.b D.d i := by
    rw [D.mem_obTile_iff]
    refine ⟨(D.yLo_lt_yHi i).le, le_rfl, le_rfl, ?_⟩
    have := D.xR_sub_xL i (D.yHi i); split_ifs at this <;> linarith [D.yLo_lt_yHi i]
  have h1 := D.obTile_subset_outer i hmid_lo
  have h2 := D.obTile_subset_outer i hmid_hi
  exact ⟨h1.2.1, by linarith [h2.1, h2.2.2]⟩

lemma slice_x_bounds {i : Fin n} {y : ℝ} (hy1 : D.yLo i ≤ y) (hy2 : y ≤ D.yHi i) :
    0 ≤ D.xL i y ∧ D.xR i y ≤ D.L - y := by
  have h1 : (D.xL i y, y) ∈ obTile D.a D.b D.d i := by
    rw [D.mem_obTile_iff]; refine ⟨hy1, hy2, le_rfl, ?_⟩
    have := D.xR_sub_xL i y; split_ifs at this <;> linarith
  have h2 : (D.xR i y, y) ∈ obTile D.a D.b D.d i := by
    rw [D.mem_obTile_iff]; refine ⟨hy1, hy2, ?_, le_rfl⟩
    have := D.xR_sub_xL i y; split_ifs at this <;> linarith
  have ho1 := D.obTile_subset_outer i h1
  have ho2 := D.obTile_subset_outer i h2
  exact ⟨ho1.1, by linarith [ho2.2.2]⟩

lemma slice_disjoint {i j : Fin n} (hij : i ≠ j) {y : ℝ}
    (hi1 : D.yLo i < y) (hi2 : y < D.yHi i) (hj1 : D.yLo j < y) (hj2 : y < D.yHi j) :
    Disjoint (Set.Ioo (D.xL i y) (D.xR i y)) (Set.Ioo (D.xL j y) (D.xR j y)) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hi : (x, y) ∈ interior (obTile D.a D.b D.d i) :=
    (D.mem_interior_obTile_iff i (x, y)).mpr ⟨hi1, hi2, hxi.1, hxi.2⟩
  have hj : (x, y) ∈ interior (obTile D.a D.b D.d j) :=
    (D.mem_interior_obTile_iff j (x, y)).mpr ⟨hj1, hj2, hxj.1, hxj.2⟩
  exact Set.disjoint_left.mp (D.hdisj i j hij) hi hj

end ObliqueDissection

-- Pure 1D interval tiling lemma
lemma interval_partition_chain {ι : Type*} [DecidableEq ι]
    (A : Finset ι) (l r : ι → ℝ) (a b : ℝ) (hab : a < b)
    (hin : ∀ i ∈ A, a ≤ l i ∧ l i < r i ∧ r i ≤ b)
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j)))
    (hcov : ∀ x ∈ Set.Icc a b, ∃ i ∈ A, l i ≤ x ∧ x ≤ r i) :
    ∃ chain : List ι,
      chain.Nodup ∧ (∀ i, i ∈ chain ↔ i ∈ A) ∧
      ∃ hne : chain ≠ [],
        l (chain.head hne) = a ∧ r (chain.getLast hne) = b ∧
        chain.IsChain (fun i j => r i = l j) := by
  suffices ∀ (k : ℕ) (A : Finset ι) (a b : ℝ), A.card = k → a < b →
      (∀ i ∈ A, a ≤ l i ∧ l i < r i ∧ r i ≤ b) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j))) →
      (∀ x ∈ Set.Icc a b, ∃ i ∈ A, l i ≤ x ∧ x ≤ r i) →
      ∃ chain : List ι,
        chain.Nodup ∧ (∀ i, i ∈ chain ↔ i ∈ A) ∧
        ∃ hne : chain ≠ [],
          l (chain.head hne) = a ∧ r (chain.getLast hne) = b ∧
          chain.IsChain (fun i j => r i = l j) from
    this A.card A a b rfl hab hin hdisj hcov
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A a b hcard hab hin hdisj hcov
    have hAne : A.Nonempty := by
      obtain ⟨i, hi, _⟩ := hcov a ⟨le_rfl, hab.le⟩
      exact ⟨i, hi⟩
    obtain ⟨i0, hi0_mem, hi0_min⟩ := A.exists_min_image l hAne
    have hi0_in := hin i0 hi0_mem
    have hli0 : l i0 = a := by
      apply le_antisymm _ hi0_in.1
      by_contra hlt; push Not at hlt
      obtain ⟨j, hj_mem, hjl, _⟩ := hcov ((a + min b (l i0)) / 2)
        ⟨by linarith [le_min hab.le hlt.le], by linarith [min_le_left b (l i0)]⟩
      have hmin_le := hi0_min j hj_mem
      have : (a + min b (l i0)) / 2 < l i0 := by linarith [min_le_right b (l i0)]
      linarith
    have hsep : ∀ j ∈ A, j ≠ i0 → r i0 ≤ l j := by
      intro j hj hne
      by_contra hlt; push Not at hlt
      have hlj_ge : l i0 ≤ l j := hi0_min j hj
      have hj_in := hin j hj
      let x := (l j + min (r i0) (r j)) / 2
      have hmin_gt : l j < min (r i0) (r j) := lt_min hlt hj_in.2.1
      have hmin_le1 : min (r i0) (r j) ≤ r i0 := min_le_left _ _
      have hmin_le2 : min (r i0) (r j) ≤ r j := min_le_right _ _
      have hx1 : x ∈ Set.Ioo (l i0) (r i0) := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      have hx2 : x ∈ Set.Ioo (l j) (r j) := ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
      exact Set.disjoint_left.mp (hdisj i0 hi0_mem j hj hne.symm) hx1 hx2
    by_cases hrb : r i0 = b
    · have hA_eq : ∀ j, j ∈ A ↔ j = i0 := by
        intro j; constructor
        · intro hj
          by_contra hne
          have := hsep j hj hne
          have := hin j hj
          linarith
        · rintro rfl; exact hi0_mem
      refine ⟨[i0], List.nodup_singleton i0, fun j => by simpa using (hA_eq j).symm,
        List.cons_ne_nil _ _, hli0, hrb, List.isChain_singleton i0⟩
    · have hrb_lt : r i0 < b := lt_of_le_of_ne hi0_in.2.2 hrb
      let A' := A.erase i0
      have hcard' : A'.card < k := by rw [← hcard]; exact Finset.card_erase_lt_of_mem hi0_mem
      have hin' : ∀ j ∈ A', r i0 ≤ l j ∧ l j < r j ∧ r j ≤ b := by
        intro j hj
        have hjm := Finset.mem_of_mem_erase hj
        have hne := Finset.ne_of_mem_erase hj
        exact ⟨hsep j hjm hne, (hin j hjm).2.1, (hin j hjm).2.2⟩
      have hdisj' : ∀ i ∈ A', ∀ j ∈ A', i ≠ j → Disjoint (Set.Ioo (l i) (r i)) (Set.Ioo (l j) (r j)) :=
        fun i hi j hj hne => hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hne
      have hcov' : ∀ x ∈ Set.Icc (r i0) b, ∃ j ∈ A', l j ≤ x ∧ x ≤ r j := by
        intro x hx
        by_cases hxeq : x = r i0
        · have hxm : ∀ m : ℕ, ∃ j ∈ A', l j ≤ r i0 + (b - r i0) / (m + 2 : ℝ) ∧
              r i0 + (b - r i0) / (m + 2 : ℝ) ≤ r j := by
            intro m
            let xm := r i0 + (b - r i0) / (m + 2 : ℝ)
            have hxm_gt : r i0 < xm := by
              dsimp [xm]; linarith [div_pos (sub_pos.mpr hrb_lt) (by positivity : (0 : ℝ) < (m + 2 : ℝ))]
            have hxm_le : xm ≤ b := by
              dsimp [xm]
              have h1 : (b - r i0) / (m + 2 : ℝ) ≤ b - r i0 :=
                div_le_self (sub_nonneg.mpr hrb_lt.le) (by linarith)
              linarith
            obtain ⟨j, hj, hjl, hjr⟩ := hcov xm ⟨by linarith [hi0_in.1, hi0_in.2.1], hxm_le⟩
            have hne : j ≠ i0 := fun heq => by subst heq; linarith
            exact ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hjl, hjr⟩
          choose jm hjm_mem hjm_l hjm_r using hxm
          have hinf : ∃ j ∈ A', Set.Infinite {m : ℕ | jm m = j} := by
            by_contra hall; push Not at hall
            have huniv : (Set.univ : Set ℕ) ⊆ ⋃ j ∈ A', {m : ℕ | jm m = j} := by
              intro m _; exact Set.mem_iUnion₂.mpr ⟨jm m, hjm_mem m, rfl⟩
            have hfin_u : (⋃ j ∈ A', {m : ℕ | jm m = j}).Finite :=
              A'.finite_toSet.biUnion (fun j hj => hall j hj)
            exact Set.infinite_univ (hfin_u.subset huniv)
          obtain ⟨j, hj_mem, hj_inf⟩ := hinf
          refine ⟨j, hj_mem, ?_, ?_⟩
          · by_contra hlt; push Not at hlt
            obtain ⟨N, hN⟩ := exists_nat_gt ((b - r i0) / (l j - r i0))
            obtain ⟨m, hm_eq, hm_gt⟩ := hj_inf.exists_gt N
            have h1 := hjm_l m; rw [hm_eq] at h1
            have hm2 : (N : ℝ) < (m + 2 : ℝ) := by exact_mod_cast (by omega : N < m + 2)
            have h2 : (b - r i0) / (l j - r i0) < (m + 2 : ℝ) := lt_trans hN hm2
            have h3 : b - r i0 < (m + 2 : ℝ) * (l j - r i0) := (div_lt_iff₀ (by linarith)).mp h2
            have h4 : (b - r i0) / (m + 2 : ℝ) < l j - r i0 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
            linarith
          · rw [hxeq]; linarith [(hin' j hj_mem).1, (hin' j hj_mem).2.1]
        · have hxgt : r i0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxeq)
          obtain ⟨j, hj, hjl, hjr⟩ := hcov x ⟨by linarith [hi0_in.1, hi0_in.2.1], hx.2⟩
          have hne : j ≠ i0 := fun heq => by subst heq; linarith
          exact ⟨j, Finset.mem_erase.mpr ⟨hne, hj⟩, hjl, hjr⟩
      obtain ⟨chain', hnodup', hmem', hne', hhd', hlast', hch'⟩ :=
        ih A'.card hcard' A' (r i0) b rfl hrb_lt hin' hdisj' hcov'
      have hi0_not : i0 ∉ chain' := fun h => (Finset.notMem_erase i0 A) ((hmem' i0).mp h)
      refine ⟨i0 :: chain', List.nodup_cons.mpr ⟨hi0_not, hnodup'⟩, ?_, List.cons_ne_nil _ _, hli0, ?_, ?_⟩
      · intro j; rw [List.mem_cons, hmem', Finset.mem_erase]
        by_cases hj : j = i0
        · subst hj; simp [hi0_mem]
        · simp [hj]
      · rw [List.getLast_cons hne']; exact hlast'
      · cases hce : chain' with
        | nil => exact absurd hce hne'
        | cons j0 rest =>
          rw [List.isChain_cons_cons]
          refine ⟨?_, by rwa [← hce]⟩
          have hhd0 : chain'.head hne' = j0 := by simp [hce]
          rw [← hhd0]; exact hhd'.symm

lemma pairwise_strict_unique {ι : Type*} {R : ι → ι → Prop}
    (hirr : ∀ x, ¬ R x x) (hasym : ∀ x y, R x y → ¬ R y x)
    {xs ys : List ι} (hxs : xs.Pairwise R) (hys : ys.Pairwise R)
    (heq : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y _ => exfalso; exact (List.not_mem_nil (a := y)) ((heq y).mpr (List.mem_cons_self ..))
  | cons x xs ih =>
    cases ys with
    | nil => exfalso; exact (List.not_mem_nil (a := x)) ((heq x).mp (List.mem_cons_self ..))
    | cons y ys =>
      rw [List.pairwise_cons] at hxs hys
      have hxy : x = y := by
        by_contra hne
        have hx_in : x ∈ ys := by
          have := (heq x).mp (List.mem_cons_self ..)
          exact (List.mem_cons.mp this).resolve_left hne
        have hy_in : y ∈ xs := by
          have := (heq y).mpr (List.mem_cons_self ..)
          exact (List.mem_cons.mp this).resolve_left (Ne.symm hne)
        exact hasym x y (hxs.1 y hy_in) (hys.1 x hx_in)
      subst hxy
      congr 1
      apply ih hxs.2 hys.2
      intro z
      have hx_not_xs : x ∉ xs := fun h => hirr x (hxs.1 x h)
      have hx_not_ys : x ∉ ys := fun h => hirr x (hys.1 x h)
      have hz := heq z
      simp only [List.mem_cons] at hz
      constructor
      · intro h; rcases hz.mp (Or.inr h) with rfl | hy
        · exact absurd h hx_not_xs
        · exact hy
      · intro h; rcases hz.mpr (Or.inr h) with rfl | hx
        · exact absurd h hx_not_ys
        · exact hx

-- Pure List gap splitting by surviving predicate
def splitGaps {α : Type*} (p : α → Bool) : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
    if p x then [] :: splitGaps p xs
    else match splitGaps p xs with
      | [] => [[x]]
      | g :: gs => (x :: g) :: gs

def joinGaps {α : Type*} : List (List α) → List α → List α
  | [], _ => []
  | [g], _ => g
  | g :: gs, s :: ss => g ++ [s] ++ joinGaps gs ss
  | g :: _, [] => g

lemma splitGaps_ne_nil {α : Type*} (p : α → Bool) (xs : List α) : splitGaps p xs ≠ [] := by
  induction xs with
  | nil => simp [splitGaps]
  | cons x xs ih =>
    unfold splitGaps
    split_ifs
    · exact List.cons_ne_nil _ _
    · cases h : splitGaps p xs with
      | nil => exact List.cons_ne_nil _ _
      | cons g gs => exact List.cons_ne_nil _ _

lemma splitGaps_length {α : Type*} (p : α → Bool) (xs : List α) :
    (splitGaps p xs).length = (xs.filter p).length + 1 := by
  induction xs with
  | nil => simp [splitGaps]
  | cons x xs ih =>
    unfold splitGaps
    by_cases hpx : p x = true
    · simp [hpx, List.filter_cons, ih]
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases h : splitGaps p xs with
      | nil => exact absurd h (splitGaps_ne_nil p xs)
      | cons g gs => simp [h] at ih ⊢; exact ih

lemma joinGaps_splitGaps {α : Type*} (p : α → Bool) (xs : List α) :
    joinGaps (splitGaps p xs) (xs.filter p) = xs := by
  induction xs with
  | nil => simp [splitGaps, joinGaps]
  | cons x xs ih =>
    unfold splitGaps
    by_cases hpx : p x = true
    · simp only [hpx, ↓reduceIte, List.filter_cons]
      cases h : splitGaps p xs with
      | nil => exact absurd h (splitGaps_ne_nil p xs)
      | cons g gs =>
        simp only [joinGaps, List.nil_append, List.singleton_append]
        congr 1; rw [← h]; exact ih
    · simp only [hpx, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
      cases h : splitGaps p xs with
      | nil => exact absurd h (splitGaps_ne_nil p xs)
      | cons g gs =>
        cases gs with
        | nil =>
          rw [h] at ih; simp only [joinGaps] at ih ⊢; rw [ih]
        | cons g2 gs2 =>
          cases hf : xs.filter p with
          | nil =>
            have hlen := splitGaps_length p xs
            rw [h, hf] at hlen; simp at hlen
          | cons s ss =>
            rw [h, hf] at ih
            simp only [joinGaps, List.cons_append] at ih ⊢
            congr 1

lemma mem_splitGaps_iff {α : Type*} (p : α → Bool) (xs : List α) (x : α) :
    (∃ g ∈ splitGaps p xs, x ∈ g) ↔ x ∈ xs ∧ p x = false := by
  induction xs with
  | nil => simp [splitGaps]
  | cons a xs ih =>
    unfold splitGaps
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte, List.mem_cons, exists_eq_or_imp, List.not_mem_nil, false_or]
      rw [ih]
      constructor
      · rintro ⟨hx, hpx⟩; exact ⟨Or.inr hx, hpx⟩
      · rintro ⟨rfl | hx, hpx⟩
        · rw [hpa] at hpx; simp at hpx
        · exact ⟨hx, hpx⟩
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpa', Bool.false_eq_true, ↓reduceIte]
      cases h : splitGaps p xs with
      | nil => exact absurd h (splitGaps_ne_nil p xs)
      | cons g gs =>
        rw [h] at ih
        simp only [List.mem_cons, exists_eq_or_imp] at ih ⊢
        constructor
        · rintro ((rfl | hxg) | ⟨g', hg', hxg'⟩)
          · exact ⟨Or.inl rfl, hpa'⟩
          · have := ih.mp (Or.inl hxg); exact ⟨Or.inr this.1, this.2⟩
          · have := ih.mp (Or.inr ⟨g', hg', hxg'⟩); exact ⟨Or.inr this.1, this.2⟩
        · rintro ⟨rfl | hx, hpx⟩
          · exact Or.inl (Or.inl rfl)
          · rcases ih.mpr ⟨hx, hpx⟩ with hxg | ⟨g', hg', hxg'⟩
            · exact Or.inl (Or.inr hxg)
            · exact Or.inr ⟨g', hg', hxg'⟩


-- ============================================================
-- Part 3B-2 (complete): Critical heights, slab slices, GeoStep -> ValidRawSeq
-- ============================================================

lemma chain_pairwise_lt_mid {ι : Type*} (l r : ι → ℝ) {xs : List ι}
    (hlr : ∀ i ∈ xs, l i < r i)
    (hch : xs.IsChain (fun i j => r i = l j)) :
    xs.Pairwise (fun i j => (l i + r i) / 2 < (l j + r j) / 2) := by
  have hle : xs.Pairwise (fun i j => r i ≤ l j) := by
    induction xs with
    | nil => exact List.Pairwise.nil
    | cons a rest ih =>
      cases rest with
      | nil => exact List.pairwise_singleton _ _
      | cons b tail =>
        rw [List.isChain_cons_cons] at hch
        have hpw := ih (fun i hi => hlr i (List.mem_cons_of_mem a hi)) hch.2
        rw [List.pairwise_cons]
        refine ⟨?_, hpw⟩
        intro c hc
        rw [List.mem_cons] at hc
        rcases hc with rfl | hct
        · exact hch.1.le
        · have hbc : r b ≤ l c := (List.pairwise_cons.mp hpw).1 c hct
          have hblt : l b < r b := hlr b (List.mem_cons_of_mem a (List.mem_cons_self ..))
          linarith [hch.1]
  refine hle.imp_of_mem ?_
  intro i j hi hj hij
  linarith [hlr i hi, hlr j hj]

lemma chain_pairwise_le_gen {ι : Type*} (l r : ι → ℝ) {xs : List ι}
    (hlr : ∀ i ∈ xs, l i ≤ r i)
    (hch : xs.IsChain (fun i j => r i = l j)) :
    xs.Pairwise (fun i j => r i ≤ l j) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.pairwise_singleton _ _
    | cons b tail =>
      rw [List.isChain_cons_cons] at hch
      have hpw := ih (fun i hi => hlr i (List.mem_cons_of_mem a hi)) hch.2
      rw [List.pairwise_cons]
      refine ⟨?_, hpw⟩
      intro c hc
      rw [List.mem_cons] at hc
      rcases hc with rfl | hct
      · exact hch.1.le
      · have hbc : r b ≤ l c := (List.pairwise_cons.mp hpw).1 c hct
        have hblt : l b ≤ r b := hlr b (List.mem_cons_of_mem a (List.mem_cons_self ..))
        linarith [hch.1]

lemma affine_eq_of_two_pts {a1 b1 a2 b2 y1 y2 : ℝ} (hne : y1 ≠ y2)
    (h1 : a1 * y1 + b1 = a2 * y1 + b2) (h2 : a1 * y2 + b1 = a2 * y2 + b2) :
    a1 = a2 ∧ b1 = b2 := by
  have ha : (a1 - a2) * (y1 - y2) = 0 := by linear_combination h1 - h2
  have ha0 : a1 = a2 := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right (sub_ne_zero.mpr hne))
  exact ⟨ha0, by subst ha0; linarith⟩

lemma chain_telescope {ι : Type*} (l r : ι → ℝ) {xs : List ι}
    (hch : xs.IsChain (fun i j => r i = l j)) (hne : xs ≠ []) :
    (xs.map (fun i => r i - l i)).sum = r (xs.getLast hne) - l (xs.head hne) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      rw [List.isChain_cons_cons] at hch
      have hne' : b :: tail ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hch.2 hne'
      simp only [List.map_cons, List.sum_cons, List.head_cons, List.getLast_cons hne'] at ih' ⊢
      linarith [hch.1]

lemma chain_append_left {α : Type*} {R : α → α → Prop} {xs ys : List α}
    (h : (xs ++ ys).IsChain R) : xs.IsChain R := by
  induction xs with
  | nil => exact List.isChain_nil
  | cons a xs ih =>
    cases xs with
    | nil => exact List.isChain_singleton a
    | cons b xs' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h ⊢
      exact ⟨h.1, ih h.2⟩

lemma chain_append_right {α : Type*} {R : α → α → Prop} {xs ys : List α}
    (h : (xs ++ ys).IsChain R) : ys.IsChain R := by
  induction xs with
  | nil => simpa using h
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact List.isChain_nil
      | cons b ys' =>
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h
        exact h.2
    | cons b xs' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h
      exact ih h.2

lemma chain_append_bridge {α : Type*} {R : α → α → Prop} {xs ys : List α}
    (h : (xs ++ ys).IsChain R) (hxs : xs ≠ []) (hys : ys ≠ []) :
    R (xs.getLast hxs) (ys.head hys) := by
  induction xs with
  | nil => exact absurd rfl hxs
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact absurd rfl hys
      | cons b ys' =>
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons] at h
        exact h.1
    | cons b xs' =>
      simp only [List.cons_append, List.isChain_cons_cons] at h
      have hne : b :: xs' ≠ [] := List.cons_ne_nil _ _
      simpa [List.getLast_cons hne] using ih h.2 hne

lemma chain_append_of {α : Type*} {R : α → α → Prop} {xs ys : List α}
    (h1 : xs.IsChain R) (h2 : ys.IsChain R)
    (hb : ∀ (hx : xs ≠ []) (hy : ys ≠ []), R (xs.getLast hx) (ys.head hy)) :
    (xs ++ ys).IsChain R := by
  induction xs with
  | nil => simpa using h2
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => exact List.isChain_singleton a
      | cons b ys' =>
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons]
        exact ⟨hb (List.cons_ne_nil _ _) (List.cons_ne_nil _ _), h2⟩
    | cons b xs' =>
      rw [List.isChain_cons_cons] at h1
      simp only [List.cons_append, List.isChain_cons_cons]
      refine ⟨h1.1, ih h1.2 fun hx hy => ?_⟩
      simpa [List.getLast_cons hx] using hb (List.cons_ne_nil _ _) hy

lemma list_head_eq_of_eq {α : Type*} {l1 l2 : List α} (h : l1 = l2) (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    l1.head h1 = l2.head h2 := by
  subst h; rfl

lemma list_getLast_eq_of_eq {α : Type*} {l1 l2 : List α} (h : l1 = l2) (h1 : l1 ≠ []) (h2 : l2 ≠ []) :
    l1.getLast h1 = l2.getLast h2 := by
  subst h; rfl

lemma list_head_take {α : Type*} {l : List α} {k : ℕ} (hk : 0 < k) (hl : l ≠ []) (ht : l.take k ≠ []) :
    (l.take k).head ht = l.head hl := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a as =>
    cases k with
    | zero => omega
    | succ k' => rfl

namespace ObliqueDissection

variable {n : ℕ} (D : ObliqueDissection n)

lemma mkNewF_of_alternating (e : Nat) {xs : List (Fin n)} {bFn : Fin n → Nat}
    (hb : ∀ i ∈ xs, bFn i = e)
    (halt : xs.IsChain (fun i j => D.isDown i ≠ D.isDown j))
    (hne : xs ≠ []) :
    xs.map (fun i => (D.isDown i, bFn i)) = mkNewF (D.isDown (xs.head hne)) e xs.length := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.length_singleton, List.head_cons, mkNewF,
        hb a (List.mem_cons_self ..)]
    | cons b tail =>
      rw [List.isChain_cons_cons] at halt
      have hne' : b :: tail ≠ [] := List.cons_ne_nil _ _
      have ih' := ih (fun i hi => hb i (List.mem_cons_of_mem a hi)) halt.2 hne'
      have hdb : D.isDown b = !D.isDown a := by
        cases h1 : D.isDown a <;> cases h2 : D.isDown b <;> simp_all
      simp only [List.map_cons, List.head_cons, hb a (List.mem_cons_self ..)]
      rw [List.length_cons, mkNewF, ← hdb]
      exact congrArg _ ih'

lemma alternating_parity_minM {xs : List (Fin n)} (hne : xs ≠ [])
    (halt : xs.IsChain (fun i j => D.isDown i ≠ D.isDown j))
    (hnotD : xs.length = 1 → D.isDown (xs.head hne) = false) :
    let sD := D.isDown (xs.head hne)
    let eD := D.isDown (xs.getLast hne)
    minM sD eD ≤ xs.length ∧ (xs.length - minM sD eD) % 2 = 0 := by
  have hpar : ∀ (ys : List (Fin n)) (hy : ys ≠ []),
      ys.IsChain (fun i j => D.isDown i ≠ D.isDown j) →
      (ys.length % 2 = 1 → D.isDown (ys.head hy) = D.isDown (ys.getLast hy)) ∧
      (ys.length % 2 = 0 → D.isDown (ys.head hy) ≠ D.isDown (ys.getLast hy)) := by
    intro ys
    induction ys with
    | nil => intro hy; exact absurd rfl hy
    | cons a rest ih =>
      intro hy hch
      cases rest with
      | nil => simp
      | cons b tail =>
        rw [List.isChain_cons_cons] at hch
        have hy' : b :: tail ≠ [] := List.cons_ne_nil _ _
        obtain ⟨ih1, ih0⟩ := ih hy' hch.2
        simp only [List.head_cons, List.getLast_cons hy', List.length_cons] at ih1 ih0 ⊢
        have hab : D.isDown b = !D.isDown a := by
          cases h1 : D.isDown a <;> cases h2 : D.isDown b <;> simp_all
        constructor
        · intro hodd
          have hne_bl := ih0 (by omega)
          rw [hab] at hne_bl
          cases h1 : D.isDown a <;> cases h2 : D.isDown ((b :: tail).getLast hy') <;> simp_all
        · intro heven
          have heq_bl := ih1 (by omega)
          rw [hab] at heq_bl
          cases h1 : D.isDown a <;> cases h2 : D.isDown ((b :: tail).getLast hy') <;> simp_all
  obtain ⟨hp1, hp0⟩ := hpar xs hne halt
  dsimp only
  have hlen_pos : 1 ≤ xs.length := List.length_pos_iff.mpr hne
  unfold minM
  cases hs : D.isDown (xs.head hne) <;> cases he : D.isDown (xs.getLast hne)
  · change 1 ≤ xs.length ∧ (xs.length - 1) % 2 = 0
    have hodd : xs.length % 2 = 1 := by
      by_contra hne1; have h0 : xs.length % 2 = 0 := by omega
      exact hp0 h0 (by rw [hs, he])
    omega
  · change 2 ≤ xs.length ∧ (xs.length - 2) % 2 = 0
    have heven : xs.length % 2 = 0 := by
      by_contra hne0; have h1 : xs.length % 2 = 1 := by omega
      have := hp1 h1; rw [hs, he] at this; simp at this
    omega
  · change 2 ≤ xs.length ∧ (xs.length - 2) % 2 = 0
    have heven : xs.length % 2 = 0 := by
      by_contra hne0; have h1 : xs.length % 2 = 1 := by omega
      have := hp1 h1; rw [hs, he] at this; simp at this
    omega
  · change 3 ≤ xs.length ∧ (xs.length - 3) % 2 = 0
    have hodd : xs.length % 2 = 1 := by
      by_contra hne1; have h0 : xs.length % 2 = 0 := by omega
      exact hp0 h0 (by rw [hs, he])
    have hne1 : xs.length ≠ 1 := by
      intro h1; have := hnotD h1; rw [hs] at this; simp at this
    omega

/-- A single verified geometric horizontal-segment rewrite step. -/
structure GeoStep where
  yEv : ℝ
  l : Nat
  r : Nat
  wIn : List (Fin n)
  wOut : List (Fin n)
  hwIn_ne : wIn ≠ []
  hwOut_ne : wOut ≠ []
  hwIn_yHi : ∀ i ∈ wIn, D.yHi i = yEv
  hwOut_yLo : ∀ j ∈ wOut, D.yLo j = yEv
  hwIn_alt : wIn.IsChain (fun i j => D.isDown i ≠ D.isDown j)
  hwOut_alt : wOut.IsChain (fun i j => D.isDown i ≠ D.isDown j)
  hhead_eq : D.isDown (wIn.head hwIn_ne) = D.isDown (wOut.head hwOut_ne)
  hlast_eq : D.isDown (wIn.getLast hwIn_ne) = D.isDown (wOut.getLast hwOut_ne)
  hwIn_not_U : wIn.length = 1 → D.isDown (wIn.head hwIn_ne) = true
  hwOut_not_D : wOut.length = 1 → D.isDown (wOut.head hwOut_ne) = false
  hwidth_eq : ((wIn.filter (fun i => D.isDown i)).map D.side).sum =
              ((wOut.filter (fun j => !D.isDown j)).map D.side).sum

lemma sum_widths_yHi_eq {y : ℝ} {xs : List (Fin n)} (hy : ∀ i ∈ xs, D.yHi i = y) :
    (xs.map (fun i => D.xR i y - D.xL i y)).sum =
      ((xs.filter (fun i => D.isDown i)).map D.side).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have ha := hy a (List.mem_cons_self ..)
    have ih' := ih (fun i hi => hy i (List.mem_cons_of_mem a hi))
    have hhead : D.xR a y - D.xL a y = if D.isDown a then D.side a else 0 := by
      rw [D.xR_sub_xL, ← ha]; cases D.isDown a <;> simp [D.yHi_sub_yLo]
    simp only [List.map_cons, List.sum_cons, List.filter_cons, hhead, ih']
    cases D.isDown a <;> simp

lemma sum_widths_yLo_eq {y : ℝ} {xs : List (Fin n)} (hy : ∀ i ∈ xs, D.yLo i = y) :
    (xs.map (fun i => D.xR i y - D.xL i y)).sum =
      ((xs.filter (fun i => !D.isDown i)).map D.side).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have ha := hy a (List.mem_cons_self ..)
    have ih' := ih (fun i hi => hy i (List.mem_cons_of_mem a hi))
    have hhead : D.xR a y - D.xL a y = if !D.isDown a then D.side a else 0 := by
      rw [D.xR_sub_xL, ← ha]; cases D.isDown a <;> simp [D.yHi_sub_yLo]
    simp only [List.map_cons, List.sum_cons, List.filter_cons, hhead, ih']
    cases D.isDown a <;> simp

lemma sum_side_filter_eq_zero_iff (p : Fin n → Bool) (xs : List (Fin n)) :
    ((xs.filter p).map D.side).sum = 0 ↔ ∀ i ∈ xs, p i = false := by
  constructor
  · intro hsum i hi
    by_contra hne
    have hp : p i = true := by cases h : p i <;> simp_all
    have hmem : i ∈ xs.filter p := List.mem_filter.mpr ⟨hi, hp⟩
    have hle : D.side i ≤ ((xs.filter p).map D.side).sum :=
      List.single_le_sum (fun x hx => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx; exact (D.side_pos j).le)
        _ (List.mem_map.mpr ⟨i, hmem, rfl⟩)
    linarith [D.side_pos i]
  · intro h
    have hf : xs.filter p = [] := List.filter_eq_nil_iff.mpr (fun i hi => by simp [h i hi])
    simp [hf]

/-- Unified analysis of a single gap (gIn, gOut) between shared prefix `pref` and suffix `suff` at height y. -/
lemma single_gap_analysis (y : ℝ) (pref gIn gOut suff : List (Fin n))
    (hneIn : pref ++ gIn ++ suff ≠ []) (hneOut : pref ++ gOut ++ suff ≠ [])
    (hchIn : (pref ++ gIn ++ suff).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y))
    (hchOut : (pref ++ gOut ++ suff).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y))
    (hhdIn : D.isDown ((pref ++ gIn ++ suff).head hneIn) = false ∧ D.xL ((pref ++ gIn ++ suff).head hneIn) y = 0)
    (hhdOut : D.isDown ((pref ++ gOut ++ suff).head hneOut) = false ∧ D.xL ((pref ++ gOut ++ suff).head hneOut) y = 0)
    (hlstIn : D.isDown ((pref ++ gIn ++ suff).getLast hneIn) = false ∧ D.xR ((pref ++ gIn ++ suff).getLast hneIn) y = D.L - y)
    (hlstOut : D.isDown ((pref ++ gOut ++ suff).getLast hneOut) = false ∧ D.xR ((pref ++ gOut ++ suff).getLast hneOut) y = D.L - y)
    (hyHi : ∀ i ∈ gIn, D.yHi i = y) (hyLo : ∀ j ∈ gOut, D.yLo j = y) :
    (gIn = [] ↔ gOut = []) ∧
    (∀ (h1 : gIn ≠ []) (h2 : gOut ≠ []),
      D.isDown (gIn.head h1) = D.isDown (gOut.head h2) ∧
      D.isDown (gIn.getLast h1) = D.isDown (gOut.getLast h2) ∧
      (gIn.length = 1 → D.isDown (gIn.head h1) = true) ∧
      (gOut.length = 1 → D.isDown (gOut.head h2) = false) ∧
      ((gIn.filter (fun i => D.isDown i)).map D.side).sum =
        ((gOut.filter (fun j => !D.isDown j)).map D.side).sum) := by
  have hch_gIn : gIn.IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y) :=
    chain_append_right (chain_append_left hchIn)
  have hch_gOut : gOut.IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y) :=
    chain_append_right (chain_append_left hchOut)
  -- Left endpoint x_a and left-parity of any nonempty gap between pref and suff
  have hleft_val : ∀ (g : List (Fin n)) (hne : g ≠ [])
      (hneF : pref ++ g ++ suff ≠ [])
      (hch : (pref ++ g ++ suff).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y))
      (hhd : D.isDown ((pref ++ g ++ suff).head hneF) = false ∧ D.xL ((pref ++ g ++ suff).head hneF) y = 0),
      (if hp : pref = [] then D.isDown (g.head hne) = false ∧ D.xL (g.head hne) y = 0
       else D.isDown (pref.getLast hp) ≠ D.isDown (g.head hne) ∧ D.xR (pref.getLast hp) y = D.xL (g.head hne) y) := by
    intro g hne hneF hch hhd
    split_ifs with hp
    · subst hp; simp only [List.nil_append] at hhd
      have hhead_eq : (g ++ suff).head (by simp [hne]) = g.head hne := List.head_append_of_ne_nil hne
      simpa [hhead_eq] using hhd
    · exact chain_append_bridge (chain_append_left hch) hp hne
  have hright_val : ∀ (g : List (Fin n)) (hne : g ≠ [])
      (hneF : pref ++ g ++ suff ≠ [])
      (hch : (pref ++ g ++ suff).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y))
      (hlst : D.isDown ((pref ++ g ++ suff).getLast hneF) = false ∧ D.xR ((pref ++ g ++ suff).getLast hneF) y = D.L - y),
      (if hs : suff = [] then D.isDown (g.getLast hne) = false ∧ D.xR (g.getLast hne) y = D.L - y
       else D.isDown (g.getLast hne) ≠ D.isDown (suff.head hs) ∧ D.xR (g.getLast hne) y = D.xL (suff.head hs) y) := by
    intro g hne hneF hch hlst
    split_ifs with hs
    · subst hs; simp only [List.append_nil] at hlst
      have hlast_eq : (pref ++ g).getLast (by simp [hne]) = g.getLast hne := List.getLast_append_of_ne_nil _ hne
      simpa [hlast_eq] using hlst
    · rw [List.append_assoc] at hch
      exact chain_append_bridge (chain_append_right hch) hne hs
  -- Show gIn = [] ↔ gOut = []
  have heqv : gIn = [] ↔ gOut = [] := by
    constructor
    · intro hIn; subst hIn
      by_contra hOut
      have hL := hleft_val gOut hOut hneOut hchOut hhdOut
      have hR := hright_val gOut hOut hneOut hchOut hlstOut
      have htel := chain_telescope (fun i => D.xL i y) (fun i => D.xR i y) (hch_gOut.imp (fun _ _ h => h.2)) hOut
      rw [D.sum_widths_yLo_eq hyLo] at htel
      by_cases hp : pref = []
      · subst hp
        by_cases hs : suff = []
        · subst hs; simp at hneIn
        · simp only [↓reduceDIte, dif_neg hs] at hL hR
          simp only [List.nil_append] at hhdIn
          have h0 : D.xL (suff.head hs) y = 0 := by simpa using hhdIn.2
          have hsum0 : ((gOut.filter (fun j => !D.isDown j)).map D.side).sum = 0 := by linarith [hL.2, hR.2, h0]
          have hall := (D.sum_side_filter_eq_zero_iff (fun j => !D.isDown j) gOut).mp hsum0
          have := hall (gOut.head hOut) (List.head_mem hOut)
          simp [hL.1] at this
      · by_cases hs : suff = []
        · subst hs
          simp only [dif_neg hp, ↓reduceDIte] at hL hR
          simp only [List.append_nil] at hlstIn
          have h1 : D.xR (pref.getLast hp) y = D.L - y := by simpa using hlstIn.2
          have hsum0 : ((gOut.filter (fun j => !D.isDown j)).map D.side).sum = 0 := by linarith [hL.2, hR.2, h1]
          have hall := (D.sum_side_filter_eq_zero_iff (fun j => !D.isDown j) gOut).mp hsum0
          have := hall (gOut.getLast hOut) (List.getLast_mem hOut)
          simp [hR.1] at this
        · simp only [dif_neg hp, dif_neg hs] at hL hR
          have hbr := chain_append_bridge (by simpa using hchIn : (pref ++ suff).IsChain _) hp hs
          have hsum0 : ((gOut.filter (fun j => !D.isDown j)).map D.side).sum = 0 := by linarith [hL.2, hR.2, hbr.2]
          have hall := (D.sum_side_filter_eq_zero_iff (fun j => !D.isDown j) gOut).mp hsum0
          -- Every element of gOut has isDown = true; since gOut alternates, gOut has length 1!
          have hhd_t : D.isDown (gOut.head hOut) = true := by
            have := hall (gOut.head hOut) (List.head_mem hOut); simpa using this
          have hlst_t : D.isDown (gOut.getLast hOut) = true := by
            have := hall (gOut.getLast hOut) (List.getLast_mem hOut); simpa using this
          have hp_f : D.isDown (pref.getLast hp) = false := by cases h : D.isDown (pref.getLast hp) <;> simp_all
          have hs_f : D.isDown (suff.head hs) = false := by cases h : D.isDown (suff.head hs) <;> simp_all
          exact hbr.1 (hp_f.trans hs_f.symm)
    · intro hOut; subst hOut
      by_contra hIn
      have hL := hleft_val gIn hIn hneIn hchIn hhdIn
      have hR := hright_val gIn hIn hneIn hchIn hlstIn
      have htel := chain_telescope (fun i => D.xL i y) (fun i => D.xR i y) (hch_gIn.imp (fun _ _ h => h.2)) hIn
      rw [D.sum_widths_yHi_eq hyHi] at htel
      by_cases hp : pref = []
      · subst hp
        by_cases hs : suff = []
        · subst hs; simp at hneOut
        · simp only [↓reduceDIte, dif_neg hs] at hL hR
          simp only [List.nil_append] at hhdOut
          have h0 : D.xL (suff.head hs) y = 0 := by simpa using hhdOut.2
          have hsum0 : ((gIn.filter (fun i => D.isDown i)).map D.side).sum = 0 := by linarith [hL.2, hR.2, h0]
          have hall := (D.sum_side_filter_eq_zero_iff (fun i => D.isDown i) gIn).mp hsum0
          have hlst_f : D.isDown (gIn.getLast hIn) = false := hall (gIn.getLast hIn) (List.getLast_mem hIn)
          have hs_f : D.isDown (suff.head hs) = false := by simpa using hhdOut.1
          exact hR.1 (hlst_f.trans hs_f.symm)
      · by_cases hs : suff = []
        · subst hs
          simp only [dif_neg hp, ↓reduceDIte] at hL hR
          simp only [List.append_nil] at hlstOut
          have h1 : D.xR (pref.getLast hp) y = D.L - y := by simpa using hlstOut.2
          have hsum0 : ((gIn.filter (fun i => D.isDown i)).map D.side).sum = 0 := by linarith [hL.2, hR.2, h1]
          have hall := (D.sum_side_filter_eq_zero_iff (fun i => D.isDown i) gIn).mp hsum0
          have hhd_f : D.isDown (gIn.head hIn) = false := hall (gIn.head hIn) (List.head_mem hIn)
          have hp_f : D.isDown (pref.getLast hp) = false := by simpa using hlstOut.1
          exact hL.1 (hp_f.trans hhd_f.symm)
        · simp only [dif_neg hp, dif_neg hs] at hL hR
          have hbr := chain_append_bridge (by simpa using hchOut : (pref ++ suff).IsChain _) hp hs
          have hsum0 : ((gIn.filter (fun i => D.isDown i)).map D.side).sum = 0 := by linarith [hL.2, hR.2, hbr.2]
          have hall := (D.sum_side_filter_eq_zero_iff (fun i => D.isDown i) gIn).mp hsum0
          have hhd_f : D.isDown (gIn.head hIn) = false := hall (gIn.head hIn) (List.head_mem hIn)
          have hlst_f : D.isDown (gIn.getLast hIn) = false := hall (gIn.getLast hIn) (List.getLast_mem hIn)
          have hp_t : D.isDown (pref.getLast hp) = true := by cases h : D.isDown (pref.getLast hp) <;> simp_all
          have hs_t : D.isDown (suff.head hs) = true := by cases h : D.isDown (suff.head hs) <;> simp_all
          exact hbr.1 (hp_t.trans hs_t.symm)
  refine ⟨heqv, fun h1 h2 => ?_⟩
  have hL1 := hleft_val gIn h1 hneIn hchIn hhdIn
  have hL2 := hleft_val gOut h2 hneOut hchOut hhdOut
  have hR1 := hright_val gIn h1 hneIn hchIn hlstIn
  have hR2 := hright_val gOut h2 hneOut hchOut hlstOut
  have hhead_and_xL : D.isDown (gIn.head h1) = D.isDown (gOut.head h2) ∧ D.xL (gIn.head h1) y = D.xL (gOut.head h2) y := by
    by_cases hp : pref = []
    · simp only [dif_pos hp] at hL1 hL2; exact ⟨hL1.1.trans hL2.1.symm, hL1.2.trans hL2.2.symm⟩
    · simp only [dif_neg hp] at hL1 hL2
      refine ⟨?_, hL1.2.symm.trans hL2.2⟩
      cases h0 : D.isDown (pref.getLast hp) <;> cases ha : D.isDown (gIn.head h1) <;>
        cases hb : D.isDown (gOut.head h2) <;> simp_all
  have hlast_and_xR : D.isDown (gIn.getLast h1) = D.isDown (gOut.getLast h2) ∧ D.xR (gIn.getLast h1) y = D.xR (gOut.getLast h2) y := by
    by_cases hs : suff = []
    · simp only [dif_pos hs] at hR1 hR2; exact ⟨hR1.1.trans hR2.1.symm, hR1.2.trans hR2.2.symm⟩
    · simp only [dif_neg hs] at hR1 hR2
      refine ⟨?_, hR1.2.trans hR2.2.symm⟩
      cases h0 : D.isDown (suff.head hs) <;> cases ha : D.isDown (gIn.getLast h1) <;>
        cases hb : D.isDown (gOut.getLast h2) <;> simp_all
  have hW : ((gIn.filter (fun i => D.isDown i)).map D.side).sum =
      ((gOut.filter (fun j => !D.isDown j)).map D.side).sum := by
    have ht1 := chain_telescope (fun i => D.xL i y) (fun i => D.xR i y) (hch_gIn.imp (fun _ _ h => h.2)) h1
    have ht2 := chain_telescope (fun i => D.xL i y) (fun i => D.xR i y) (hch_gOut.imp (fun _ _ h => h.2)) h2
    rw [D.sum_widths_yHi_eq hyHi] at ht1
    rw [D.sum_widths_yLo_eq hyLo] at ht2
    rw [ht1, ht2, hhead_and_xL.2, hlast_and_xR.2]
  refine ⟨hhead_and_xL.1, hlast_and_xR.1, ?_, ?_, hW⟩
  · intro hlen1
    by_contra hnot
    have hup : D.isDown (gIn.head h1) = false := by cases h : D.isDown (gIn.head h1) <;> simp_all
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
    simp only [List.head_cons] at hup
    simp only [List.filter_cons, hup, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
      List.map_nil, List.sum_nil] at hW
    have hall := (D.sum_side_filter_eq_zero_iff (fun j => !D.isDown j) gOut).mp hW.symm
    have := hall (gOut.head h2) (List.head_mem h2)
    have hup2 : D.isDown (gOut.head h2) = false := by rw [← hhead_and_xL.1]; simpa using hup
    simp [hup2] at this
  · intro hlen1
    by_contra hnot
    have hdn : D.isDown (gOut.head h2) = true := by cases h : D.isDown (gOut.head h2) <;> simp_all
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hlen1
    simp only [List.head_cons] at hdn
    simp only [List.filter_cons, hdn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
      List.map_nil, List.sum_nil] at hW
    have hall := (D.sum_side_filter_eq_zero_iff (fun i => D.isDown i) gIn).mp hW
    have := hall (gIn.head h1) (List.head_mem h1)
    have hdn1 : D.isDown (gIn.head h1) = true := by rw [hhead_and_xL.1]; simpa using hdn
    simp [hdn1] at this


inductive ValidGeoRun :
    List (Fin n) → List (Fin n) → List (Fin n) → List (GeoStep D) → Prop where
  | nil (F : List (Fin n)) : ValidGeoRun F F [] []
  | cons (F F_end : List (Fin n)) (dead_rest : List (Fin n))
      (st : GeoStep D) (rest : List (GeoStep D))
      (hlr : st.l ≤ st.r) (hr : st.r < F.length)
      (hslice : (F.drop st.l).take (st.r - st.l + 1) = st.wIn)
      (hnext : ValidGeoRun (F.take st.l ++ st.wOut ++ F.drop (st.r + 1)) F_end dead_rest rest) :
      ValidGeoRun F F_end (st.wIn ++ dead_rest) (st :: rest)

lemma validGeoRun_append {F1 F2 F3 d1 d2 : List (Fin n)} {s1 s2 : List (GeoStep D)}
    (h1 : ValidGeoRun D F1 F2 d1 s1) (h2 : ValidGeoRun D F2 F3 d2 s2) :
    ValidGeoRun D F1 F3 (d1 ++ d2) (s1 ++ s2) := by
  induction h1 with
  | nil => simpa using h2
  | cons F _ dr st rest hlr hr hsl _ ih =>
    rw [List.append_assoc]
    exact ValidGeoRun.cons F F3 (dr ++ d2) st (rest ++ s2) hlr hr hsl (ih h2)

lemma validGeoRun_preserve_mem {F1 F2 dead : List (Fin n)} {steps : List (GeoStep D)}
    (h : ValidGeoRun D F1 F2 dead steps) :
    (F2 ++ dead).Perm (F1 ++ (steps.map (·.wOut)).flatten) := by
  induction h with
  | nil F => simp
  | cons F F_end dr st rest hlr hr hsl _ ih =>
    simp only [List.map_cons, List.flatten_cons]
    have hF_split : F = F.take st.l ++ st.wIn ++ F.drop (st.r + 1) := by
      have h2 : F.drop st.l = st.wIn ++ F.drop (st.r + 1) := by
        have := (List.take_append_drop (st.r - st.l + 1) (F.drop st.l)).symm
        rwa [hsl, List.drop_drop, show st.l + (st.r - st.l + 1) = st.r + 1 by omega] at this
      calc F = F.take st.l ++ F.drop st.l := (List.take_append_drop st.l F).symm
        _ = F.take st.l ++ (st.wIn ++ F.drop (st.r + 1)) := by rw [h2]
        _ = F.take st.l ++ st.wIn ++ F.drop (st.r + 1) := by rw [List.append_assoc]
    have h1 : (F_end ++ (st.wIn ++ dr)).Perm (st.wIn ++ (F_end ++ dr)) := by
      rw [← List.append_assoc]
      exact List.Perm.trans (List.Perm.append List.perm_append_comm (List.Perm.refl _))
        (by rw [List.append_assoc])
    have h2 : (st.wIn ++ (F_end ++ dr)).Perm
        (st.wIn ++ ((F.take st.l ++ st.wOut ++ F.drop (st.r + 1)) ++ (rest.map (·.wOut)).flatten)) :=
      List.Perm.append (List.Perm.refl _) ih
    have h3 : (st.wIn ++ ((F.take st.l ++ st.wOut ++ F.drop (st.r + 1)) ++ (rest.map (·.wOut)).flatten)).Perm
        ((F.take st.l ++ st.wIn ++ F.drop (st.r + 1)) ++ (st.wOut ++ (rest.map (·.wOut)).flatten)) := by
      simp only [List.append_assoc]
      have ha : (st.wIn ++ (F.take st.l ++ (st.wOut ++ (F.drop (st.r + 1) ++ (rest.map (·.wOut)).flatten)))).Perm
          (F.take st.l ++ (st.wIn ++ (st.wOut ++ (F.drop (st.r + 1) ++ (rest.map (·.wOut)).flatten)))) := by
        rw [← List.append_assoc st.wIn, ← List.append_assoc (F.take st.l)]
        exact List.Perm.append_right _ List.perm_append_comm
      have hb : (F.take st.l ++ (st.wIn ++ (st.wOut ++ (F.drop (st.r + 1) ++ (rest.map (·.wOut)).flatten)))).Perm
          (F.take st.l ++ (st.wIn ++ (F.drop (st.r + 1) ++ (st.wOut ++ (rest.map (·.wOut)).flatten)))) := by
        apply List.Perm.append_left
        apply List.Perm.append_left
        rw [← List.append_assoc st.wOut, ← List.append_assoc (F.drop (st.r + 1))]
        exact List.Perm.append_right _ List.perm_append_comm
      exact ha.trans hb
    rw [← hF_split] at h3
    exact (h1.trans h2).trans h3

/-- Apply a list of GeoSteps to build ValidGeoRun across a full slab transition `joinGaps gsIn ss -> joinGaps gsOut ss`. -/
lemma slab_gaps_validGeoRun (y : ℝ)
    (gsIn gsOut : List (List (Fin n))) (ss : List (Fin n)) (pref : List (Fin n))
    (hlenIn : gsIn.length = ss.length + 1) (hlenOut : gsOut.length = ss.length + 1)
    (hneIn : pref ++ joinGaps gsIn ss ≠ []) (hneOut : pref ++ joinGaps gsOut ss ≠ [])
    (hchIn : (pref ++ joinGaps gsIn ss).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y))
    (hchOut : (pref ++ joinGaps gsOut ss).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y))
    (hhdIn : D.isDown ((pref ++ joinGaps gsIn ss).head hneIn) = false ∧ D.xL ((pref ++ joinGaps gsIn ss).head hneIn) y = 0)
    (hhdOut : D.isDown ((pref ++ joinGaps gsOut ss).head hneOut) = false ∧ D.xL ((pref ++ joinGaps gsOut ss).head hneOut) y = 0)
    (hlstIn : D.isDown ((pref ++ joinGaps gsIn ss).getLast hneIn) = false ∧ D.xR ((pref ++ joinGaps gsIn ss).getLast hneIn) y = D.L - y)
    (hlstOut : D.isDown ((pref ++ joinGaps gsOut ss).getLast hneOut) = false ∧ D.xR ((pref ++ joinGaps gsOut ss).getLast hneOut) y = D.L - y)
    (hyHi : ∀ g ∈ gsIn, ∀ i ∈ g, D.yHi i = y)
    (hyLo : ∀ g ∈ gsOut, ∀ j ∈ g, D.yLo j = y) :
    ∃ (dead : List (Fin n)) (steps : List (GeoStep D)),
      ValidGeoRun D (pref ++ joinGaps gsIn ss) (pref ++ joinGaps gsOut ss) dead steps ∧
      dead.Perm gsIn.flatten ∧
      (steps.map (·.wOut)).flatten.Perm gsOut.flatten ∧
      (∀ st ∈ steps, st.yEv = y) := by
  induction ss generalizing gsIn gsOut pref with
  | nil =>
    obtain ⟨gIn, rfl⟩ := List.length_eq_one_iff.mp hlenIn
    obtain ⟨gOut, rfl⟩ := List.length_eq_one_iff.mp hlenOut
    simp only [joinGaps, List.flatten_singleton] at hneIn hneOut hchIn hchOut hhdIn hhdOut hlstIn hlstOut ⊢
    have hgap := D.single_gap_analysis y pref gIn gOut []
      (by simpa using hneIn) (by simpa using hneOut)
      (by simpa using hchIn) (by simpa using hchOut)
      (by simpa using hhdIn) (by simpa using hhdOut)
      (by simpa using hlstIn) (by simpa using hlstOut)
      (hyHi gIn (List.mem_cons_self ..)) (hyLo gOut (List.mem_cons_self ..))
    by_cases h1 : gIn = []
    · have h2 : gOut = [] := hgap.1.mp h1
      subst h1; subst h2
      exact ⟨[], [], ValidGeoRun.nil _, List.Perm.refl _, List.Perm.refl _, fun _ h => by simp at h⟩
    · have h2 : gOut ≠ [] := fun h => h1 (hgap.1.mpr h)
      obtain ⟨hheq, hleq, hnotU, hnotD, hweq⟩ := hgap.2 h1 h2
      let st : GeoStep D :=
        ⟨y, pref.length, pref.length + gIn.length - 1, gIn, gOut, h1, h2,
          hyHi gIn (List.mem_cons_self ..), hyLo gOut (List.mem_cons_self ..),
          (chain_append_right hchIn).imp (fun _ _ h => h.1),
          (chain_append_right hchOut).imp (fun _ _ h => h.1),
          hheq, hleq, hnotU, hnotD, hweq⟩
      have hglen : 1 ≤ gIn.length := List.length_pos_iff.mpr h1
      have hlr : st.l ≤ st.r := by dsimp [st]; omega
      have hr : st.r < (pref ++ gIn).length := by simp [st]; omega
      have hsl : ((pref ++ gIn).drop st.l).take (st.r - st.l + 1) = st.wIn := by
        dsimp [st]
        rw [List.drop_left]
        have : pref.length + gIn.length - 1 - pref.length + 1 = gIn.length := by omega
        rw [this, List.take_length]
      have hrep : (pref ++ gIn).take st.l ++ st.wOut ++ (pref ++ gIn).drop (st.r + 1) = pref ++ gOut := by
        dsimp [st]
        rw [List.take_left]
        have hd : (pref ++ gIn).drop (pref.length + gIn.length - 1 + 1) = [] :=
          List.drop_eq_nil_of_le (by simp; omega)
        rw [hd, List.append_nil]
      refine ⟨gIn ++ [], [st], ?_, by simp, by simp [st], fun s hs => by simp at hs; rw [hs]⟩
      exact ValidGeoRun.cons (pref ++ gIn) (pref ++ gOut) [] st [] hlr hr hsl
        (by rw [hrep]; exact ValidGeoRun.nil _)
  | cons s ss' ih =>
    cases gsIn with
    | nil => simp at hlenIn
    | cons gIn gsIn' =>
      cases gsOut with
      | nil => simp at hlenOut
      | cons gOut gsOut' =>
        have hlenIn' : gsIn'.length = ss'.length + 1 := by simp at hlenIn; omega
        have hlenOut' : gsOut'.length = ss'.length + 1 := by simp at hlenOut; omega
        have hgsIn'_ne : gsIn' ≠ [] := by intro h; rw [h] at hlenIn'; simp at hlenIn'
        have hgsOut'_ne : gsOut' ≠ [] := by intro h; rw [h] at hlenOut'; simp at hlenOut'
        have hjIn : joinGaps (gIn :: gsIn') (s :: ss') = gIn ++ [s] ++ joinGaps gsIn' ss' := by
          cases h : gsIn' with
          | nil => exact absurd h hgsIn'_ne
          | cons _ _ => rfl
        have hjOut : joinGaps (gOut :: gsOut') (s :: ss') = gOut ++ [s] ++ joinGaps gsOut' ss' := by
          cases h : gsOut' with
          | nil => exact absurd h hgsOut'_ne
          | cons _ _ => rfl
        have hneIn1 : pref ++ (gIn ++ [s] ++ joinGaps gsIn' ss') ≠ [] := by rwa [← hjIn]
        have hneOut1 : pref ++ (gOut ++ [s] ++ joinGaps gsOut' ss') ≠ [] := by rwa [← hjOut]
        have hchIn1 : (pref ++ (gIn ++ [s] ++ joinGaps gsIn' ss')).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y) := by rwa [← hjIn]
        have hchOut1 : (pref ++ (gOut ++ [s] ++ joinGaps gsOut' ss')).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y) := by rwa [← hjOut]
        have hhdIn1 : D.isDown ((pref ++ (gIn ++ [s] ++ joinGaps gsIn' ss')).head hneIn1) = false ∧ D.xL ((pref ++ (gIn ++ [s] ++ joinGaps gsIn' ss')).head hneIn1) y = 0 := by simpa [hjIn] using hhdIn
        have hhdOut1 : D.isDown ((pref ++ (gOut ++ [s] ++ joinGaps gsOut' ss')).head hneOut1) = false ∧ D.xL ((pref ++ (gOut ++ [s] ++ joinGaps gsOut' ss')).head hneOut1) y = 0 := by simpa [hjOut] using hhdOut
        have hlstIn1 : D.isDown ((pref ++ (gIn ++ [s] ++ joinGaps gsIn' ss')).getLast hneIn1) = false ∧ D.xR ((pref ++ (gIn ++ [s] ++ joinGaps gsIn' ss')).getLast hneIn1) y = D.L - y := by simpa [hjIn] using hlstIn
        have hlstOut1 : D.isDown ((pref ++ (gOut ++ [s] ++ joinGaps gsOut' ss')).getLast hneOut1) = false ∧ D.xR ((pref ++ (gOut ++ [s] ++ joinGaps gsOut' ss')).getLast hneOut1) y = D.L - y := by simpa [hjOut] using hlstOut
        clear hneIn hneOut hchIn hchOut hhdIn hhdOut hlstIn hlstOut
        have hneIn := hneIn1; have hneOut := hneOut1; have hchIn := hchIn1; have hchOut := hchOut1
        have hhdIn := hhdIn1; have hhdOut := hhdOut1; have hlstIn := hlstIn1; have hlstOut := hlstOut1
        rw [hjIn, hjOut]
        -- Build intermediate state: pref ++ gOut ++ [s] ++ joinGaps gsIn' ss'
        let suffIn := [s] ++ joinGaps gsIn' ss'
        let suffOut := [s] ++ joinGaps gsOut' ss'
        -- Notice pref ++ gOut ++ suffIn is ALSO a valid alternating chain from (UP, 0) to (UP, L-y)
        -- because gOut connects pref to [s] identically to gIn!
        have hIn_assoc : pref ++ (gIn ++ [s] ++ joinGaps gsIn' ss') = pref ++ gIn ++ suffIn := by
          simp [suffIn, List.append_assoc]
        have hOut_assoc : pref ++ (gOut ++ [s] ++ joinGaps gsOut' ss') = pref ++ gOut ++ suffOut := by
          simp [suffOut, List.append_assoc]
        -- Build chain property for pref ++ gOut ++ suffIn using single_gap_analysis on (pref ++ gIn ++ suffIn) vs (pref ++ gOut ++ suffOut)!
        -- Wait: suffIn and suffOut BOTH start with `s`! So gOut connects to `s` on the right, and `suffIn` starts with `s`!
        have hneMid : pref ++ gOut ++ suffIn ≠ [] := by simp [suffIn]
        have hchMid : (pref ++ gOut ++ suffIn).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ D.xR i y = D.xL j y) := by
          rw [hOut_assoc] at hchOut; rw [hIn_assoc] at hchIn
          have h1 : (pref ++ gOut).IsChain _ := chain_append_left hchOut
          have h2 : suffIn.IsChain _ := chain_append_right hchIn
          refine chain_append_of h1 h2 fun hpo hsi => ?_
          have hb := chain_append_bridge hchOut hpo (by simp [suffOut] : suffOut ≠ [])
          simpa [suffIn, suffOut] using hb
        have hneIn_a : pref ++ gIn ++ suffIn ≠ [] := by rw [← hIn_assoc]; exact hneIn
        have hneOut_a : pref ++ gOut ++ suffOut ≠ [] := by rw [← hOut_assoc]; exact hneOut
        have hhdIn_a : D.isDown ((pref ++ gIn ++ suffIn).head hneIn_a) = false ∧
            D.xL ((pref ++ gIn ++ suffIn).head hneIn_a) y = 0 := by
          rw [list_head_eq_of_eq hIn_assoc.symm hneIn_a hneIn]; exact hhdIn
        have hlstIn_a : D.isDown ((pref ++ gIn ++ suffIn).getLast hneIn_a) = false ∧
            D.xR ((pref ++ gIn ++ suffIn).getLast hneIn_a) y = D.L - y := by
          rw [list_getLast_eq_of_eq hIn_assoc.symm hneIn_a hneIn]; exact hlstIn
        have hhdOut_a : D.isDown ((pref ++ gOut ++ suffOut).head hneOut_a) = false ∧
            D.xL ((pref ++ gOut ++ suffOut).head hneOut_a) y = 0 := by
          rw [list_head_eq_of_eq hOut_assoc.symm hneOut_a hneOut]; exact hhdOut
        have hhdMid : D.isDown ((pref ++ gOut ++ suffIn).head hneMid) = false ∧
            D.xL ((pref ++ gOut ++ suffIn).head hneMid) y = 0 := by
          have hhead_eq : (pref ++ gOut ++ suffIn).head hneMid = (pref ++ gOut ++ suffOut).head hneOut_a := by
            by_cases hpo : pref ++ gOut = []
            · simp [hpo, suffIn, suffOut]
            · rw [List.head_append_of_ne_nil hpo, List.head_append_of_ne_nil hpo]
          rw [hhead_eq]; exact hhdOut_a
        have hlstMid : D.isDown ((pref ++ gOut ++ suffIn).getLast hneMid) = false ∧
            D.xR ((pref ++ gOut ++ suffIn).getLast hneMid) y = D.L - y := by
          have hne_si : suffIn ≠ [] := by simp [suffIn]
          have hlast_eq : (pref ++ gOut ++ suffIn).getLast hneMid =
              (pref ++ gIn ++ suffIn).getLast hneIn_a := by
            rw [List.getLast_append_of_ne_nil _ hne_si, List.getLast_append_of_ne_nil _ hne_si]
          rw [hlast_eq]; exact hlstIn_a
        -- Now apply single_gap_analysis to pref, gIn, gOut, suffIn!
        have hgap := D.single_gap_analysis y pref gIn gOut suffIn
          hneIn_a hneMid
          (by rw [← hIn_assoc]; exact hchIn) hchMid
          hhdIn_a hhdMid
          hlstIn_a hlstMid
          (hyHi gIn (List.mem_cons_self ..)) (hyLo gOut (List.mem_cons_self ..))
        -- Apply IH on pref' := pref ++ gOut ++ [s], gsIn', gsOut', ss'!
        let pref' := pref ++ gOut ++ [s]
        have hMid_eq : pref' ++ joinGaps gsIn' ss' = pref ++ gOut ++ suffIn := by
          simp [pref', suffIn, List.append_assoc]
        have hEnd_eq : pref' ++ joinGaps gsOut' ss' = pref ++ (gOut ++ [s] ++ joinGaps gsOut' ss') := by
          simp [pref', List.append_assoc]
        obtain ⟨dead_rest, steps_rest, hrun_rest, hperm_in_rest, hperm_out_rest, hy_rest⟩ :=
          ih gsIn' gsOut' pref' hlenIn' hlenOut'
            (by rw [hMid_eq]; exact hneMid) (by rw [hEnd_eq]; exact hneOut)
            (by rw [hMid_eq]; exact hchMid) (by rw [hEnd_eq]; exact hchOut)
            (by simpa [hMid_eq] using hhdMid) (by simpa [hEnd_eq] using hhdOut)
            (by simpa [hMid_eq] using hlstMid) (by simpa [hEnd_eq] using hlstOut)
            (fun g hg => hyHi g (List.mem_cons_of_mem _ hg))
            (fun g hg => hyLo g (List.mem_cons_of_mem _ hg))
        rw [hMid_eq, hEnd_eq] at hrun_rest
        by_cases h1 : gIn = []
        · have h2 : gOut = [] := hgap.1.mp h1
          subst h1; subst h2
          refine ⟨dead_rest, steps_rest, ?_, by simpa using hperm_in_rest, by simpa using hperm_out_rest, hy_rest⟩
          simpa [suffIn, List.append_assoc] using hrun_rest
        · have h2 : gOut ≠ [] := fun h => h1 (hgap.1.mpr h)
          obtain ⟨hheq, hleq, hnotU, hnotD, hweq⟩ := hgap.2 h1 h2
          rw [hIn_assoc] at hchIn
          let st : GeoStep D :=
            ⟨y, pref.length, pref.length + gIn.length - 1, gIn, gOut, h1, h2,
              hyHi gIn (List.mem_cons_self ..), hyLo gOut (List.mem_cons_self ..),
              (chain_append_right (chain_append_left hchIn)).imp (fun _ _ h => h.1),
              (chain_append_right (chain_append_left hchMid)).imp (fun _ _ h => h.1),
              hheq, hleq, hnotU, hnotD, hweq⟩
          have hglen : 1 ≤ gIn.length := List.length_pos_iff.mpr h1
          have hlr : st.l ≤ st.r := by dsimp [st]; omega
          have hr : st.r < (pref ++ gIn ++ suffIn).length := by simp [st]; omega
          have hsl : ((pref ++ gIn ++ suffIn).drop st.l).take (st.r - st.l + 1) = st.wIn := by
            dsimp [st]
            rw [List.append_assoc, List.drop_left]
            have : pref.length + gIn.length - 1 - pref.length + 1 = gIn.length := by omega
            rw [this, List.take_left]
          have hrep : (pref ++ gIn ++ suffIn).take st.l ++ st.wOut ++ (pref ++ gIn ++ suffIn).drop (st.r + 1) =
              pref ++ gOut ++ suffIn := by
            dsimp [st]
            have hadd : pref.length + gIn.length - 1 + 1 = (pref ++ gIn).length := by simp; omega
            have ht : (pref ++ gIn ++ suffIn).take pref.length = pref := by
              rw [List.append_assoc, List.take_left]
            have hd : (pref ++ gIn ++ suffIn).drop (pref.length + gIn.length - 1 + 1) = suffIn := by
              rw [hadd, List.drop_left]
            rw [ht, hd]
          refine ⟨gIn ++ dead_rest, st :: steps_rest, ?_, ?_, ?_, ?_⟩
          · rw [hIn_assoc]
            exact ValidGeoRun.cons (pref ++ gIn ++ suffIn) _ dead_rest st steps_rest hlr hr hsl
              (by rw [hrep]; exact hrun_rest)
          · simp only [List.flatten_cons]; exact List.Perm.append (List.Perm.refl _) hperm_in_rest
          · simp only [List.map_cons, List.flatten_cons, st]
            exact List.Perm.append (List.Perm.refl _) hperm_out_rest
          · intro s hs
            simp only [List.mem_cons] at hs
            rcases hs with rfl | hs'
            · rfl
            · exact hy_rest s hs'

set_option maxHeartbeats 1200000 in
/-- Main theorem of Part 3B-2: any ObliqueDissection of size n ≥ 2 yields a ValidRawSeq! -/
theorem exists_validRawSeq (D : ObliqueDissection n) (hn : 2 ≤ n) :
    ∃ (u0 : Nat) (Y : Nat → ℝ) (ops : List RawStep),
      2 ≤ u0 ∧ 2 * u0 - 1 ≤ n - 1 ∧
      ValidRawSeq n (mkNewF false 0 (2 * u0 - 1)) [] (2 * u0 - 1) 0 Y ops := by
  classical
  -- 1. Critical heights Hlist (abstracted as free variables so isDefEq never unfolds Finset.sort)
  let Hset : Finset ℝ := {0, D.L} ∪ Finset.univ.image D.yLo ∪ Finset.univ.image D.yHi
  obtain ⟨Hlist, hHlist_eq⟩ : ∃ l : List ℝ, l = Hset.sort (· ≤ ·) := ⟨_, rfl⟩
  have h0_mem : (0 : ℝ) ∈ Hlist := by rw [hHlist_eq, Finset.mem_sort]; simp [Hset]
  have hL_mem : D.L ∈ Hlist := by rw [hHlist_eq, Finset.mem_sort]; simp [Hset]
  have hH_sorted : Hlist.Pairwise (· < ·) := by
    have hle : Hlist.Pairwise (· ≤ ·) := hHlist_eq ▸ Finset.pairwise_sort Hset (· ≤ ·)
    have hnd : Hlist.Nodup := hHlist_eq ▸ Finset.sort_nodup Hset (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij)
        (fun h => (Nat.ne_of_lt hij) (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)))
  have hH_len_ge2 : 2 ≤ Hlist.length := by
    have hcard : 2 ≤ Hset.card := by
      have hsub : ({0, D.L} : Finset ℝ) ⊆ Hset := by
        intro x hx; simp only [Hset, Finset.mem_union]; exact Or.inl (Or.inl hx)
      calc 2 = ({0, D.L} : Finset ℝ).card := by rw [Finset.card_pair D.hL.ne]
        _ ≤ Hset.card := Finset.card_le_card hsub
    rw [hHlist_eq, Finset.length_sort]; exact hcard
  obtain ⟨m, hm_eq⟩ : ∃ m' : Nat, m' = Hlist.length - 1 := ⟨_, rfl⟩
  have hm_pos : 1 ≤ m := by omega
  let h (k : Nat) : ℝ := Hlist.getD k 0
  have h_get : ∀ k (hk : k ≤ m), h k = Hlist[k]'(by omega) := by
    intro k hk; simp [h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show k < Hlist.length by omega)]
  have h_strict : ∀ a b, a < b → b ≤ m → h a < h b := by
    intro a b hab hbm
    rw [h_get a (by omega), h_get b hbm]
    exact List.pairwise_iff_getElem.mp hH_sorted a b (by omega) (by omega) hab
  have h_mono : ∀ a b, a ≤ b → b ≤ m → h a ≤ h b := by
    intro a b hab hbm
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (h_strict a b hlt hbm).le
  have h_mem_bounds : ∀ x ∈ Hlist, 0 ≤ x ∧ x ≤ D.L := by
    intro x hx
    rw [hHlist_eq, Finset.mem_sort] at hx
    simp only [Hset, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    rcases hx with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact ⟨le_rfl, D.hL.le⟩
    · exact ⟨D.hL.le, le_rfl⟩
    · exact ⟨(D.yLo_nonneg_and_yHi_le_L i).1, le_trans (D.yLo_lt_yHi i).le (D.yLo_nonneg_and_yHi_le_L i).2⟩
    · exact ⟨le_trans (D.yLo_nonneg_and_yHi_le_L i).1 (D.yLo_lt_yHi i).le, (D.yLo_nonneg_and_yHi_le_L i).2⟩
  have h_zero : h 0 = 0 := by
    have h0ge : 0 ≤ h 0 := (h_mem_bounds (h 0) (by rw [h_get 0 (by omega)]; exact List.getElem_mem _)).1
    obtain ⟨idx, hidx, h0eq⟩ := List.getElem_of_mem h0_mem
    have hle : h 0 ≤ h idx := h_mono 0 idx (Nat.zero_le _) (by omega)
    rw [h_get idx (by omega), h0eq] at hle
    exact le_antisymm hle h0ge
  have h_last : h m = D.L := by
    have hmle : h m ≤ D.L := (h_mem_bounds (h m) (by rw [h_get m le_rfl]; exact List.getElem_mem _)).2
    obtain ⟨idx, hidx, hLeq⟩ := List.getElem_of_mem hL_mem
    have hge : h idx ≤ h m := h_mono idx m (by omega) le_rfl
    rw [h_get idx (by omega), hLeq] at hge
    exact le_antisymm hmle hge
  have hyLo_idx : ∀ i : Fin n, ∃ k ≤ m, D.yLo i = h k := by
    intro i
    have hmem : D.yLo i ∈ Hlist := by rw [hHlist_eq, Finset.mem_sort]; simp [Hset]
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
    exact ⟨k, by omega, by rw [h_get k (by omega), heq]⟩
  have hyHi_idx : ∀ i : Fin n, ∃ k ≤ m, D.yHi i = h k := by
    intro i
    have hmem : D.yHi i ∈ Hlist := by rw [hHlist_eq, Finset.mem_sort]; simp [Hset]
    obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hmem
    exact ⟨k, by omega, by rw [h_get k (by omega), heq]⟩
  have hmem_act_of_tile : ∀ (k : Nat) (hk : k < m) (i : Fin n) (x y : ℝ),
      h k < y → y < h (k + 1) → (x, y) ∈ obTile D.a D.b D.d i →
      D.yLo i ≤ h k ∧ h (k + 1) ≤ D.yHi i := by
    intro k hk i x y hy1 hy2 hmem
    have hm := (D.mem_obTile_iff i (x, y)).mp hmem
    obtain ⟨kl, hklm, hkl⟩ := hyLo_idx i
    obtain ⟨kh, hkhm, hkh⟩ := hyHi_idx i
    have hkl_le : kl ≤ k := by
      by_contra hgt; have := h_mono (k + 1) kl (by omega) hklm; linarith [hm.1]
    have hkh_ge : k + 1 ≤ kh := by
      by_contra hlt; have := h_mono kh k (by omega) (by omega); linarith [hm.2.1]
    exact ⟨by rw [hkl]; exact h_mono kl k hkl_le (by omega),
           by rw [hkh]; exact h_mono (k + 1) kh hkh_ge hkhm⟩
  -- 2. Slab slices
  let Act (k : Nat) : Finset (Fin n) := Finset.univ.filter (fun i => D.yLo i ≤ h k ∧ h (k + 1) ≤ D.yHi i)
  have hchain_at : ∀ (k : Nat) (hk : k < m) (y : ℝ), h k < y → y < h (k + 1) →
      ∃ ch : List (Fin n),
        ch.Nodup ∧ (∀ i, i ∈ ch ↔ i ∈ Act k) ∧
        ∃ hne : ch ≠ [],
          D.xL (ch.head hne) y = 0 ∧ D.xR (ch.getLast hne) y = D.L - y ∧
          ch.IsChain (fun i j => D.xR i y = D.xL j y) := by
    intro k hk y hy1 hy2
    have hy0 : 0 < y := lt_of_le_of_lt (h_zero ▸ h_mono 0 k (Nat.zero_le _) (by omega)) hy1
    have hyL : y < D.L := lt_of_lt_of_le hy2 (h_last ▸ h_mono (k + 1) m (by omega) le_rfl)
    refine interval_partition_chain (Act k) (fun i => D.xL i y) (fun i => D.xR i y) 0 (D.L - y) (by linarith) ?_ ?_ ?_
    · intro i hi
      have hact := (Finset.mem_filter.mp hi).2
      have hyl : D.yLo i < y := lt_of_le_of_lt hact.1 hy1
      have hyh : y < D.yHi i := lt_of_lt_of_le hy2 hact.2
      have hb := D.slice_x_bounds hyl.le hyh.le
      exact ⟨hb.1, D.xL_lt_xR hyl hyh, hb.2⟩
    · intro i hi j hj hij
      have hai := (Finset.mem_filter.mp hi).2
      have haj := (Finset.mem_filter.mp hj).2
      exact D.slice_disjoint hij (lt_of_le_of_lt hai.1 hy1) (lt_of_lt_of_le hy2 hai.2)
        (lt_of_le_of_lt haj.1 hy1) (lt_of_lt_of_le hy2 haj.2)
    · intro x hx
      have hxo : (x, y) ∈ obOuter D.L := ⟨hx.1, hy0.le, by linarith [hx.2]⟩
      rw [← D.hcover] at hxo
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxo
      have hact := hmem_act_of_tile k hk i x y hy1 hy2 hi
      have hm := (D.mem_obTile_iff i (x, y)).mp hi
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hact⟩, hm.2.2.1, hm.2.2.2⟩
  let yMid (k : Nat) : ℝ := (h k + h (k + 1)) / 2
  have hyMid_mem : ∀ k, k < m → h k < yMid k ∧ yMid k < h (k + 1) := by
    intro k hk; have hlt := h_strict k (k + 1) (by omega) (by omega)
    exact ⟨by dsimp [yMid]; linarith, by dsimp [yMid]; linarith⟩
  choose slice hslice_nd hslice_mem hslice_ne hslice_hd_mid hslice_last_mid hslice_ch_mid using
    fun (k : Fin m) => hchain_at k.1 k.2 (yMid k.1) (hyMid_mem k.1 k.2).1 (hyMid_mem k.1 k.2).2
  let xMid (i : Fin n) (y : ℝ) : ℝ := (D.xL i y + D.xR i y) / 2
  have hxMid_cont : ∀ i, Continuous (xMid i) := fun i => by
    unfold xMid xL xR; split_ifs <;> fun_prop
  have hxMid_ne : ∀ (k : Fin m) (i j : Fin n), i ∈ Act k.1 → j ∈ Act k.1 → i ≠ j →
      ∀ t, h k.1 < t → t < h (k.1 + 1) → xMid i t ≠ xMid j t := by
    intro k i j hi hj hij t ht1 ht2 heq
    have hai := (Finset.mem_filter.mp hi).2
    have haj := (Finset.mem_filter.mp hj).2
    have hdi := D.slice_disjoint hij (lt_of_le_of_lt hai.1 ht1) (lt_of_lt_of_le ht2 hai.2)
      (lt_of_le_of_lt haj.1 ht1) (lt_of_lt_of_le ht2 haj.2)
    have hxi : xMid i t ∈ Set.Ioo (D.xL i t) (D.xR i t) := by
      have := D.xL_lt_xR (lt_of_le_of_lt hai.1 ht1) (lt_of_lt_of_le ht2 hai.2)
      exact ⟨by dsimp [xMid]; linarith, by dsimp [xMid]; linarith⟩
    have hxj : xMid i t ∈ Set.Ioo (D.xL j t) (D.xR j t) := by
      rw [heq]
      have := D.xL_lt_xR (lt_of_le_of_lt haj.1 ht1) (lt_of_lt_of_le ht2 haj.2)
      exact ⟨by dsimp [xMid]; linarith, by dsimp [xMid]; linarith⟩
    exact Set.disjoint_left.mp hdi hxi hxj
  have hslice_all_y : ∀ (k : Fin m) (y : ℝ), h k.1 < y → y < h (k.1 + 1) →
      D.xL ((slice k).head (hslice_ne k)) y = 0 ∧
      D.xR ((slice k).getLast (hslice_ne k)) y = D.L - y ∧
      (slice k).IsChain (fun i j => D.xR i y = D.xL j y) := by
    intro k y hy1 hy2
    obtain ⟨chy, hchy_nd, hchy_mem, hchy_ne, hchy_hd, hchy_last, hchy_ch⟩ := hchain_at k.1 k.2 y hy1 hy2
    have heq : chy = slice k := by
      have hpw_chy : chy.Pairwise (fun i j => xMid i y < xMid j y) :=
        chain_pairwise_lt_mid (fun i => D.xL i y) (fun i => D.xR i y)
          (fun i hi => by
            have ha := (Finset.mem_filter.mp ((hchy_mem i).mp hi)).2
            exact D.xL_lt_xR (lt_of_le_of_lt ha.1 hy1) (lt_of_lt_of_le hy2 ha.2))
          hchy_ch
      have hpw_mid : (slice k).Pairwise (fun i j => xMid i (yMid k.1) < xMid j (yMid k.1)) :=
        chain_pairwise_lt_mid (fun i => D.xL i (yMid k.1)) (fun i => D.xR i (yMid k.1))
          (fun i hi => by
            have ha := (Finset.mem_filter.mp ((hslice_mem k i).mp hi)).2
            exact D.xL_lt_xR (lt_of_le_of_lt ha.1 (hyMid_mem k.1 k.2).1)
              (lt_of_lt_of_le (hyMid_mem k.1 k.2).2 ha.2))
          (hslice_ch_mid k)
      have hpw_slice : (slice k).Pairwise (fun i j => xMid i y < xMid j y) := by
        refine hpw_mid.imp_of_mem ?_
        intro i j hi hj hlt_mid
        have hiA := (hslice_mem k i).mp hi
        have hjA := (hslice_mem k j).mp hj
        have hij : i ≠ j := fun h => by subst h; linarith
        by_contra hge; push Not at hge
        have hne_y : xMid i y ≠ xMid j y := hxMid_ne k i j hiA hjA hij y hy1 hy2
        have hlt_y : xMid j y < xMid i y := lt_of_le_of_ne hge hne_y.symm
        let f (t : ℝ) : ℝ := xMid j t - xMid i t
        have hf_cont : Continuous f := (hxMid_cont j).sub (hxMid_cont i)
        have hf0_in : (0 : ℝ) ∈ Set.uIcc (f (yMid k.1)) (f y) := by
          rw [Set.uIcc_of_ge (by dsimp [f]; linarith)]
          exact ⟨by dsimp [f]; linarith, by dsimp [f]; linarith⟩
        obtain ⟨t, ht_mem, ht_zero⟩ := intermediate_value_uIcc hf_cont.continuousOn hf0_in
        have ht1 : h k.1 < t := by
          rcases le_total (yMid k.1) y with hle | hle
          · rw [Set.uIcc_of_le hle] at ht_mem; linarith [(hyMid_mem k.1 k.2).1, ht_mem.1]
          · rw [Set.uIcc_of_ge hle] at ht_mem; linarith [hy1, ht_mem.1]
        have ht2 : t < h (k.1 + 1) := by
          rcases le_total (yMid k.1) y with hle | hle
          · rw [Set.uIcc_of_le hle] at ht_mem; linarith [hy2, ht_mem.2]
          · rw [Set.uIcc_of_ge hle] at ht_mem; linarith [(hyMid_mem k.1 k.2).2, ht_mem.2]
        exact hxMid_ne k i j hiA hjA hij t ht1 ht2 (by dsimp [f] at ht_zero; linarith)
      exact pairwise_strict_unique (fun i => lt_irrefl (xMid i y)) (fun _ _ => lt_asymm)
        hpw_chy hpw_slice (fun i => (hchy_mem i).trans (hslice_mem k i).symm)
    subst heq; exact ⟨hchy_hd, hchy_last, hchy_ch⟩
  -- 3. Affine extrapolation
  have hslice_global : ∀ (k : Fin m),
      D.isDown ((slice k).head (hslice_ne k)) = false ∧
      (∀ y : ℝ, D.xL ((slice k).head (hslice_ne k)) y = 0) ∧
      D.isDown ((slice k).getLast (hslice_ne k)) = false ∧
      (∀ y : ℝ, D.xR ((slice k).getLast (hslice_ne k)) y = D.L - y) ∧
      (slice k).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ ∀ y : ℝ, D.xR i y = D.xL j y) := by
    intro k
    have hlt := h_strict k.1 (k.1 + 1) (by omega) (by omega)
    let y1 := (2 * h k.1 + h (k.1 + 1)) / 3
    let y2 := (h k.1 + 2 * h (k.1 + 1)) / 3
    have hy12 : y1 ≠ y2 := by dsimp [y1, y2]; linarith
    have h1 := hslice_all_y k y1 (by dsimp [y1]; linarith) (by dsimp [y1]; linarith)
    have h2 := hslice_all_y k y2 (by dsimp [y2]; linarith) (by dsimp [y2]; linarith)
    have hxL_aff : ∀ i y, D.xL i y = (if D.isDown i then -1 else 0) * y + (if D.isDown i then D.a i + D.yLo i else D.a i) := by
      intro i y; unfold xL; split_ifs <;> ring
    have hxR_aff : ∀ i y, D.xR i y = (if D.isDown i then 0 else -1) * y + (if D.isDown i then D.a i else D.a i + D.yHi i) := by
      intro i y; unfold xR; split_ifs <;> ring
    have hhd : D.isDown ((slice k).head (hslice_ne k)) = false ∧
        ∀ y : ℝ, D.xL ((slice k).head (hslice_ne k)) y = 0 := by
      let idx := (slice k).head (hslice_ne k)
      have ha1 : D.xL idx y1 = 0 := h1.1
      have ha2 : D.xL idx y2 = 0 := h2.1
      rw [hxL_aff] at ha1 ha2
      obtain ⟨hc, hd⟩ := affine_eq_of_two_pts
        (a1 := if D.isDown idx then -1 else 0)
        (b1 := if D.isDown idx then D.a idx + D.yLo idx else D.a idx)
        (a2 := 0) (b2 := 0) hy12 (by linarith) (by linarith)
      have hdn : D.isDown idx = false := by
        cases hf : D.isDown idx
        · rfl
        · rw [hf] at hc; simp at hc
      exact ⟨hdn, fun y => by change D.xL idx y = 0; rw [hxL_aff, hc, hd]; ring⟩
    have hlt_last : D.isDown ((slice k).getLast (hslice_ne k)) = false ∧
        ∀ y : ℝ, D.xR ((slice k).getLast (hslice_ne k)) y = D.L - y := by
      let idx := (slice k).getLast (hslice_ne k)
      have ha1 : D.xR idx y1 = D.L - y1 := h1.2.1
      have ha2 : D.xR idx y2 = D.L - y2 := h2.2.1
      rw [hxR_aff] at ha1 ha2
      obtain ⟨hc, hd⟩ := affine_eq_of_two_pts
        (a1 := if D.isDown idx then 0 else -1)
        (b1 := if D.isDown idx then D.a idx else D.a idx + D.yHi idx)
        (a2 := -1) (b2 := D.L) hy12 (by linarith) (by linarith)
      have hdn : D.isDown idx = false := by
        cases hf : D.isDown idx
        · rfl
        · rw [hf] at hc; simp at hc
      exact ⟨hdn, fun y => by change D.xR idx y = D.L - y; rw [hxR_aff, hc, hd]; ring⟩
    have hch_both : (slice k).IsChain (fun i j => D.isDown i ≠ D.isDown j ∧ ∀ y : ℝ, D.xR i y = D.xL j y) := by
      have hcomb : (slice k).IsChain (fun i j => D.xR i y1 = D.xL j y1 ∧ D.xR i y2 = D.xL j y2) := by
        clear hhd hlt_last
        have h_imp : ∀ (R1 R2 : Fin n → Fin n → Prop) (xs : List (Fin n)),
            xs.IsChain R1 → xs.IsChain R2 → xs.IsChain (fun a b => R1 a b ∧ R2 a b) := by
          intro R1 R2 xs c1 c2
          induction xs with
          | nil => exact List.isChain_nil
          | cons a rest ih =>
            cases rest with
            | nil => exact List.isChain_singleton a
            | cons b tail => rw [List.isChain_cons_cons] at c1 c2 ⊢; exact ⟨⟨c1.1, c2.1⟩, ih c1.2 c2.2⟩
        exact h_imp _ _ _ h1.2.2 h2.2.2
      refine hcomb.imp ?_
      intro i j ⟨he1, he2⟩
      rw [hxR_aff, hxL_aff] at he1 he2
      obtain ⟨hc, hd⟩ := affine_eq_of_two_pts hy12 he1 he2
      have hne_d : D.isDown i ≠ D.isDown j := by
        cases hi : D.isDown i <;> cases hj : D.isDown j <;> simp_all
      exact ⟨hne_d, fun y => by rw [hxR_aff, hxL_aff, hc, hd]⟩
    exact ⟨hhd.1, hhd.2, hlt_last.1, hlt_last.2, hch_both⟩
  -- 4. Boundary facts
  let k0 : Fin m := ⟨0, by omega⟩
  let km : Fin m := ⟨m - 1, by omega⟩
  have hslice0_odd : (slice k0).length % 2 = 1 := by
    have hpar := D.alternating_parity_minM (hslice_ne k0) ((hslice_global k0).2.2.2.2.imp (fun _ _ h => h.1))
      (fun _ => (hslice_global k0).1)
    have h1 := (hslice_global k0).1
    have h2 := (hslice_global k0).2.2.1
    simp only [h1, h2, minM, Bool.not_false, Bool.and_self, ↓reduceIte] at hpar
    omega
  have hslice0_ge3 : 3 ≤ (slice k0).length := by
    have hlen_pos : 1 ≤ (slice k0).length := List.length_pos_iff.mpr (hslice_ne k0)
    by_contra hlt3
    have hlen1 : (slice k0).length = 1 := by omega
    obtain ⟨i0, hi0_eq⟩ := List.length_eq_one_iff.mp hlen1
    have hi0_hd : (slice k0).head (hslice_ne k0) = i0 := by simp [hi0_eq]
    have hi0_last : (slice k0).getLast (hslice_ne k0) = i0 := by simp [hi0_eq]
    have hi0_up : D.isDown i0 = false := by rw [← hi0_hd]; exact (hslice_global k0).1
    have hi0_xL : ∀ y, D.xL i0 y = 0 := by rw [← hi0_hd]; exact (hslice_global k0).2.1
    have hi0_xR : ∀ y, D.xR i0 y = D.L - y := by rw [← hi0_last]; exact (hslice_global k0).2.2.2.1
    have hi0_a : D.a i0 = 0 := by have := hi0_xL 0; simp [xL, hi0_up] at this; exact this
    have hi0_yHi : D.yHi i0 = D.L := by
      have := hi0_xR 0; simp [xR, hi0_up, hi0_a] at this; exact this
    have hi0_yLo : D.yLo i0 = 0 := by
      have hi0_in : i0 ∈ Act 0 := (hslice_mem k0 i0).mp (by simp [hi0_eq])
      have ha := (Finset.mem_filter.mp hi0_in).2
      have hge := (D.yLo_nonneg_and_yHi_le_L i0).1
      rw [h_zero] at ha; exact le_antisymm ha.1 hge
    have hj_ex : ∃ j : Fin n, j ≠ i0 := by
      by_cases h0 : (⟨0, by omega⟩ : Fin n) = i0
      · exact ⟨⟨1, by omega⟩, fun h => by have := h.trans h0.symm; simp at this⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    obtain ⟨j, hjne⟩ := hj_ex
    let ym := (D.yLo j + D.yHi j) / 2
    let xm := (D.xL j ym + D.xR j ym) / 2
    have hylt : D.yLo j < ym ∧ ym < D.yHi j := ⟨by dsimp [ym]; linarith [D.yLo_lt_yHi j], by dsimp [ym]; linarith [D.yLo_lt_yHi j]⟩
    have hxlt : D.xL j ym < xm ∧ xm < D.xR j ym := ⟨by dsimp [xm]; linarith [D.xL_lt_xR hylt.1 hylt.2], by dsimp [xm]; linarith [D.xL_lt_xR hylt.1 hylt.2]⟩
    have hj_int : (xm, ym) ∈ interior (obTile D.a D.b D.d j) :=
      (D.mem_interior_obTile_iff j (xm, ym)).mpr ⟨hylt.1, hylt.2, hxlt.1, hxlt.2⟩
    have hxb := D.slice_x_bounds hylt.1.le hylt.2.le
    have hyb := D.yLo_nonneg_and_yHi_le_L j
    have hi0_int : (xm, ym) ∈ interior (obTile D.a D.b D.d i0) := by
      rw [D.mem_interior_obTile_iff, hi0_yLo, hi0_yHi, hi0_xL ym, hi0_xR ym]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    exact Set.disjoint_left.mp (D.hdisj j i0 hjne) hj_int hi0_int
  have hslice_last_len1 : (slice km).length = 1 := by
    have htel := chain_telescope (fun i => D.xL i D.L) (fun i => D.xR i D.L)
      ((hslice_global km).2.2.2.2.imp (fun _ _ h => h.2 D.L)) (hslice_ne km)
    rw [(hslice_global km).2.2.2.1 D.L, (hslice_global km).2.1 D.L, sub_self, sub_zero] at htel
    have hyHi_eq : ∀ i ∈ slice km, D.yHi i = D.L := by
      intro i hi
      have ha := (Finset.mem_filter.mp ((hslice_mem km i).mp hi)).2
      have hkm1 : km.1 + 1 = m := by dsimp [km]; omega
      rw [hkm1, h_last] at ha
      exact le_antisymm (D.yLo_nonneg_and_yHi_le_L i).2 ha.2
    rw [D.sum_widths_yHi_eq hyHi_eq] at htel
    have hall := (D.sum_side_filter_eq_zero_iff (fun i => D.isDown i) (slice km)).mp htel
    cases hsk : slice km with
    | nil => exact absurd hsk (hslice_ne km)
    | cons a rest =>
      cases rest with
      | nil => rfl
      | cons b tail =>
        have hch := (hslice_global km).2.2.2.2
        rw [hsk, List.isChain_cons_cons] at hch
        exact absurd ((hall a (by simp [hsk])).trans (hall b (by simp [hsk])).symm) hch.1.1
  -- 5. Surviving subsequence agreement across k (for 1 ≤ k < m)
  let Surv (k : Nat) (i : Fin n) : Bool := decide (D.yLo i < h k ∧ h k < D.yHi i)
  have hsurv_filter_eq : ∀ (k : Nat) (hk1 : 1 ≤ k) (hkm : k < m),
      (slice ⟨k - 1, by omega⟩).filter (Surv k) = (slice ⟨k, hkm⟩).filter (Surv k) := by
    intro k hk1 hkm
    have hmem_iff : ∀ i, i ∈ (slice ⟨k - 1, by omega⟩).filter (Surv k) ↔
        i ∈ (slice ⟨k, hkm⟩).filter (Surv k) := by
      intro i
      simp only [List.mem_filter, hslice_mem, Act, Finset.mem_filter, Finset.mem_univ, true_and,
        Surv, decide_eq_true_eq]
      have hk_sub : k - 1 + 1 = k := by omega
      rw [hk_sub]
      constructor
      · rintro ⟨_, h1, h2⟩
        refine ⟨⟨h1.le, ?_⟩, h1, h2⟩
        obtain ⟨kh, hkhm, hkh⟩ := hyHi_idx i
        rw [hkh] at h2 ⊢
        have : k + 1 ≤ kh := by by_contra hlt; have := h_mono kh k (by omega) (by omega); linarith
        exact h_mono (k + 1) kh this hkhm
      · rintro ⟨_, h1, h2⟩
        refine ⟨⟨?_, h2.le⟩, h1, h2⟩
        obtain ⟨kl, hklm, hkl⟩ := hyLo_idx i
        rw [hkl] at h1 ⊢
        have : kl ≤ k - 1 := by by_contra hgt; have := h_mono k kl (by omega) hklm; linarith
        exact h_mono kl (k - 1) this (by omega)
    have hpw : ∀ (idx : Fin m), h idx.1 ≤ h k → h k ≤ h (idx.1 + 1) →
        ((slice idx).filter (Surv k)).Pairwise (fun i j => xMid i (h k) < xMid j (h k)) := by
      intro idx hlo hhi
      have hpw_le : (slice idx).Pairwise (fun i j => D.xR i (h k) ≤ D.xL j (h k)) :=
        chain_pairwise_le_gen (fun i => D.xL i (h k)) (fun i => D.xR i (h k))
          (fun i hi => by
            have ha := (Finset.mem_filter.mp ((hslice_mem idx i).mp hi)).2
            have := D.xR_sub_xL i (h k)
            split_ifs at this <;> linarith)
          ((hslice_global idx).2.2.2.2.imp (fun _ _ hp => hp.2 (h k)))
      refine (hpw_le.filter (Surv k)).imp_of_mem ?_
      intro i j hi hj hij
      have hsi := (decide_eq_true_eq.mp (List.mem_filter.mp hi).2)
      have hsj := (decide_eq_true_eq.mp (List.mem_filter.mp hj).2)
      have hxi := D.xL_lt_xR hsi.1 hsi.2
      have hxj := D.xL_lt_xR hsj.1 hsj.2
      dsimp [xMid]; linarith
    exact pairwise_strict_unique (R := fun i j => xMid i (h k) < xMid j (h k))
      (fun i => lt_irrefl (xMid i (h k))) (fun _ _ => lt_asymm)
      (hpw ⟨k - 1, by omega⟩ (h_mono (k - 1) k (by omega) (by omega)) (by rw [show k - 1 + 1 = k by omega]))
      (hpw ⟨k, hkm⟩ le_rfl (h_mono k (k + 1) (by omega) (by omega)))
      hmem_iff
  -- 6. Build full ValidGeoRun from slice k0 to slice km across k = 1 .. m - 1!
  have hfull_run : ∀ (K : Nat) (hKm : K < m),
      ∃ (dead : List (Fin n)) (steps : List (GeoStep D)),
        ValidGeoRun D (slice k0) (slice ⟨K, hKm⟩) dead steps ∧
        (∀ i : Fin n, i ∈ dead ↔ D.yHi i ≤ h K) ∧
        dead.Nodup ∧
        (∀ i : Fin n, i ∈ (steps.map (·.wOut)).flatten ↔ 0 < D.yLo i ∧ D.yLo i ≤ h K) ∧
        (steps.map (·.wOut)).flatten.Nodup := by
    intro K
    induction K with
    | zero =>
      intro h0m
      refine ⟨[], [], ValidGeoRun.nil _, ?_, List.nodup_nil, ?_, List.nodup_nil⟩
      · intro i; simp only [List.not_mem_nil, false_iff, not_le, h_zero]
        linarith [D.yLo_nonneg_and_yHi_le_L i, D.yLo_lt_yHi i]
      · intro i; simp only [List.map_nil, List.flatten_nil, List.not_mem_nil, false_iff, not_and, not_le, h_zero]
        intro hpos; exact hpos
    | succ K' ih =>
      intro hKm
      obtain ⟨dead0, steps0, hrun0, hdead0_mem, hdead0_nd, hout0_mem, hout0_nd⟩ := ih (by omega)
      -- Transition from slice ⟨K', _⟩ to slice ⟨K' + 1, hKm⟩ at height y = h (K' + 1)!
      let kPrev : Fin m := ⟨K', by omega⟩
      let kCur : Fin m := ⟨K' + 1, hKm⟩
      let y := h (K' + 1)
      let ss := (slice kPrev).filter (Surv (K' + 1))
      let gsIn := splitGaps (Surv (K' + 1)) (slice kPrev)
      let gsOut := splitGaps (Surv (K' + 1)) (slice kCur)
      have hss_eq : ss = (slice kCur).filter (Surv (K' + 1)) := hsurv_filter_eq (K' + 1) (by omega) hKm
      have hjIn : joinGaps gsIn ss = slice kPrev := joinGaps_splitGaps _ _
      have hjOut : joinGaps gsOut ss = slice kCur := by rw [hss_eq]; exact joinGaps_splitGaps _ _
      have hyHi_gs : ∀ g ∈ gsIn, ∀ i ∈ g, D.yHi i = y := by
        intro g hg i hi
        have hmem := (mem_splitGaps_iff (Surv (K' + 1)) (slice kPrev) i).mp ⟨g, hg, hi⟩
        have ha := (Finset.mem_filter.mp ((hslice_mem kPrev i).mp hmem.1)).2
        have hns : ¬ (D.yLo i < y ∧ y < D.yHi i) := by simpa [Surv] using hmem.2
        have hlt1 : D.yLo i < y := lt_of_le_of_lt ha.1 (h_strict K' (K' + 1) (by omega) (by omega))
        have hle2 : y ≤ D.yHi i := ha.2
        have hge2 : D.yHi i ≤ y := by by_contra hgt; push Not at hgt; exact hns ⟨hlt1, hgt⟩
        exact le_antisymm hge2 hle2
      have hyLo_gs : ∀ g ∈ gsOut, ∀ j ∈ g, D.yLo j = y := by
        intro g hg j hj
        have hmem := (mem_splitGaps_iff (Surv (K' + 1)) (slice kCur) j).mp ⟨g, hg, hj⟩
        have ha := (Finset.mem_filter.mp ((hslice_mem kCur j).mp hmem.1)).2
        have hns : ¬ (D.yLo j < y ∧ y < D.yHi j) := by simpa [Surv] using hmem.2
        have hlt2 : y < D.yHi j := lt_of_lt_of_le (h_strict (K' + 1) (K' + 2) (by omega) (by omega)) ha.2
        have hle1 : D.yLo j ≤ y := ha.1
        have hge1 : y ≤ D.yLo j := by by_contra hlt; push Not at hlt; exact hns ⟨hlt, hlt2⟩
        exact le_antisymm hle1 hge1
      have hglobPrev := hslice_global kPrev
      have hglobCur := hslice_global kCur
      obtain ⟨dead1, steps1, hrun1, hperm_in1, hperm_out1, _⟩ :=
        D.slab_gaps_validGeoRun y gsIn gsOut ss []
          (splitGaps_length _ _) (by rw [hss_eq]; exact splitGaps_length _ _)
          (by simpa [hjIn] using hslice_ne kPrev) (by simpa [hjOut] using hslice_ne kCur)
          (by simpa [hjIn] using hglobPrev.2.2.2.2.imp (fun _ _ p => ⟨p.1, p.2 y⟩))
          (by simpa [hjOut] using hglobCur.2.2.2.2.imp (fun _ _ p => ⟨p.1, p.2 y⟩))
          (by simpa [hjIn] using And.intro hglobPrev.1 (hglobPrev.2.1 y))
          (by simpa [hjOut] using And.intro hglobCur.1 (hglobCur.2.1 y))
          (by simpa [hjIn] using And.intro hglobPrev.2.2.1 (hglobPrev.2.2.2.1 y))
          (by simpa [hjOut] using And.intro hglobCur.2.2.1 (hglobCur.2.2.2.1 y))
          hyHi_gs hyLo_gs
      simp only [List.nil_append, hjIn, hjOut] at hrun1
      -- Membership of gsIn.flatten and gsOut.flatten
      have hgsIn_mem : ∀ i : Fin n, i ∈ gsIn.flatten ↔ D.yHi i = y := by
        intro i; rw [List.mem_flatten, mem_splitGaps_iff]
        constructor
        · rintro ⟨hi_sl, hns⟩
          obtain ⟨g, hg, hig⟩ := (mem_splitGaps_iff (Surv (K' + 1)) (slice kPrev) i).mpr ⟨hi_sl, hns⟩
          exact hyHi_gs g hg i hig
        · intro heq
          have heq' : D.yHi i = h (K' + 1) := heq
          refine ⟨?_, by simp [Surv, heq']⟩
          rw [hslice_mem]; simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, heq'.symm.le⟩
          obtain ⟨kl, hklm, hkl⟩ := hyLo_idx i
          have hlt : h kl < h (K' + 1) := by rw [← hkl, ← heq']; exact D.yLo_lt_yHi i
          have hkl_le : kl ≤ K' := by by_contra hgt; have := h_mono (K' + 1) kl (by omega) hklm; linarith
          rw [hkl]; exact h_mono kl K' hkl_le (by omega)
      have hgsOut_mem : ∀ j : Fin n, j ∈ gsOut.flatten ↔ D.yLo j = y := by
        intro j; rw [List.mem_flatten, mem_splitGaps_iff]
        constructor
        · rintro ⟨hj_sl, hns⟩
          obtain ⟨g, hg, hjg⟩ := (mem_splitGaps_iff (Surv (K' + 1)) (slice kCur) j).mpr ⟨hj_sl, hns⟩
          exact hyLo_gs g hg j hjg
        · intro heq
          have heq' : D.yLo j = h (K' + 1) := heq
          refine ⟨?_, by simp [Surv, heq']⟩
          rw [hslice_mem]; simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨heq'.le, ?_⟩
          obtain ⟨kh, hkhm, hkh⟩ := hyHi_idx j
          have hlt : h (K' + 1) < h kh := by rw [← heq', ← hkh]; exact D.yLo_lt_yHi j
          have hkh_ge : K' + 2 ≤ kh := by by_contra hlt'; have := h_mono kh (K' + 1) (by omega) (by omega); linarith
          rw [hkh]; exact h_mono (K' + 2) kh hkh_ge hkhm
      -- Nodup of gsIn.flatten and gsOut.flatten (they are sublists of Nodup slice!)
      have hflat_nd : ∀ (p : Fin n → Bool) (xs : List (Fin n)), xs.Nodup → (splitGaps p xs).flatten.Nodup := by
        intro p xs hnd
        have hperm : ((splitGaps p xs).flatten ++ xs.filter p).Perm xs := by
          -- Prove by induction on xs
          clear hnd
          induction xs with
          | nil => simp [splitGaps]
          | cons a rest ih =>
            unfold splitGaps
            by_cases hpa : p a = true
            · simp only [hpa, ↓reduceIte, List.flatten_cons, List.nil_append, List.filter_cons]
              exact List.perm_middle.trans (List.Perm.cons a ih)
            · simp only [hpa, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
              cases h : splitGaps p rest with
              | nil => exact absurd h (splitGaps_ne_nil p rest)
              | cons g gs =>
                rw [h] at ih
                simpa [List.flatten_cons] using List.Perm.cons a ih
        exact (hperm.nodup_iff.mpr hnd).of_append_left
      have hdead1_nd : dead1.Nodup := hperm_in1.nodup_iff.mpr (hflat_nd _ _ (hslice_nd kPrev))
      have hout1_nd : (steps1.map (·.wOut)).flatten.Nodup := hperm_out1.nodup_iff.mpr (hflat_nd _ _ (hslice_nd kCur))
      have hlt_K : h K' < y := h_strict K' (K' + 1) (by omega) (by omega)
      refine ⟨dead0 ++ dead1, steps0 ++ steps1, D.validGeoRun_append hrun0 hrun1, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [List.mem_append, hdead0_mem, hperm_in1.mem_iff, hgsIn_mem]
        constructor
        · rintro (hle | heq)
          · exact le_trans hle hlt_K.le
          · exact heq.le
        · intro hle
          obtain ⟨kh, hkhm, hkh⟩ := hyHi_idx i
          rw [hkh] at hle ⊢
          have hkh_le : kh ≤ K' + 1 := by by_contra hgt; have := h_strict (K' + 1) kh (by omega) hkhm; linarith
          rcases Nat.eq_or_lt_of_le hkh_le with rfl | hlt'
          · exact Or.inr rfl
          · exact Or.inl (h_mono kh K' (by omega) (by omega))
      · rw [List.nodup_append]
        refine ⟨hdead0_nd, hdead1_nd, fun i hi0 j hj1 heq => ?_⟩
        subst heq
        have h1 := (hdead0_mem i).mp hi0
        have h2 := (hgsIn_mem i).mp (hperm_in1.mem_iff.mp hj1)
        linarith
      · intro i
        rw [List.map_append, List.flatten_append, List.mem_append, hout0_mem, hperm_out1.mem_iff, hgsOut_mem]
        have hy_pos : 0 < y := lt_of_le_of_lt (h_zero ▸ h_mono 0 K' (Nat.zero_le _) (by omega)) hlt_K
        constructor
        · rintro (⟨hp, hle⟩ | heq)
          · exact ⟨hp, le_trans hle hlt_K.le⟩
          · exact ⟨by linarith, heq.le⟩
        · rintro ⟨hp, hle⟩
          obtain ⟨kl, hklm, hkl⟩ := hyLo_idx i
          rw [hkl] at hle hp ⊢
          have hkl_le : kl ≤ K' + 1 := by by_contra hgt; have := h_strict (K' + 1) kl (by omega) hklm; linarith
          rcases Nat.eq_or_lt_of_le hkl_le with rfl | hlt'
          · exact Or.inr rfl
          · exact Or.inl ⟨hp, h_mono kl K' (by omega) (by omega)⟩
      · rw [List.map_append, List.flatten_append, List.nodup_append]
        refine ⟨hout0_nd, hout1_nd, fun i hi0 j hj1 heq => ?_⟩
        subst heq
        have h1 := ((hout0_mem i).mp hi0).2
        have h2 := (hgsOut_mem i).mp (hperm_out1.mem_iff.mp hj1)
        linarith
  obtain ⟨dead_all, steps_all, hrun_all, hdead_all_mem, hdead_all_nd, hout_all_mem, hout_all_nd⟩ :=
    hfull_run (m - 1) (by omega)
  -- 7. Convert ValidGeoRun D (slice k0) (slice km) dead_all steps_all into ValidRawSeq!
  -- Define u0 from (slice k0).length = 2 * u0 - 1
  let u0 : Nat := ((slice k0).length + 1) / 2
  have hu0_ge2 : 2 ≤ u0 := by dsimp [u0]; omega
  have hu0_len : 2 * u0 - 1 = (slice k0).length := by dsimp [u0]; omega
  -- All tiles appear in (slice km ++ dead_all) and it is Nodup, so its length is n!
  have hall_mem_km : ∀ i : Fin n, i ∈ slice km ++ dead_all := by
    intro i
    rw [List.mem_append, hdead_all_mem]
    by_cases hle : D.yHi i ≤ h (m - 1)
    · exact Or.inr hle
    · push Not at hle
      left; rw [hslice_mem]; simp only [Act, Finset.mem_filter, Finset.mem_univ, true_and]
      have hkm1 : km.1 + 1 = m := by dsimp [km]; omega
      obtain ⟨kh, hkhm, hkh⟩ := hyHi_idx i
      have hkh_eq : kh = m := by
        by_contra hne
        have : h kh ≤ h (m - 1) := h_mono kh (m - 1) (by omega) (by omega)
        linarith
      obtain ⟨kl, hklm, hkl⟩ := hyLo_idx i
      have hkl_le : kl ≤ m - 1 := by
        have hlt : h kl < h kh := by rw [← hkl, ← hkh]; exact D.yLo_lt_yHi i
        by_contra hgt; have : kh ≤ kl := by omega
        have := h_mono kh kl this hklm; linarith
      exact ⟨by rw [hkl]; exact h_mono kl (m - 1) hkl_le (by omega), by rw [hkm1, ← hkh_eq, ← hkh]⟩
  have hall_nd : (slice km ++ dead_all).Nodup := by
    rw [List.nodup_append]
    refine ⟨hslice_nd km, hdead_all_nd, fun i hi j hj heq => ?_⟩
    subst heq
    have ha := (Finset.mem_filter.mp ((hslice_mem km i).mp hi)).2
    have hkm1 : km.1 + 1 = m := by dsimp [km]; omega
    have h1 : h m ≤ D.yHi i := by simpa [hkm1] using ha.2
    have h2 : D.yHi i ≤ h (m - 1) := (hdead_all_mem i).mp hj
    have hlt := h_strict (m - 1) m (by omega) le_rfl
    linarith
  have hall_len : (slice km ++ dead_all).length = n := by
    have hsub : (slice km ++ dead_all).toFinset = Finset.univ := by
      ext i; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]; exact hall_mem_km i
    calc (slice km ++ dead_all).length
        = (slice km ++ dead_all).toFinset.card := (List.toFinset_card_of_nodup hall_nd).symm
      _ = (Finset.univ : Finset (Fin n)).card := by rw [hsub]
      _ = n := Fintype.card_fin n
  have hperm_all := D.validGeoRun_preserve_mem hrun_all
  have htot_len : (slice k0).length + (steps_all.map (·.wOut)).flatten.length = n := by
    have := hperm_all.length_eq
    rw [hall_len, List.length_append] at this
    exact this.symm
  -- Also slice k0 has length <= n - 1 (since steps_all must be nonempty? Wait: if m = 1, slice k0 = slice km has length 1, contradicting hslice0_ge3!)
  have hu0_le : 2 * u0 - 1 ≤ n - 1 := by
    have hsteps_ne : steps_all ≠ [] := by
      intro hnil
      have hnil_eq : ∀ {F1 F2 d}, D.ValidGeoRun F1 F2 d [] → F1 = F2 := by
        intro F1 F2 d h; cases h; rfl
      have heq := hnil_eq (hnil ▸ hrun_all)
      have hlen : (slice k0).length = (slice km).length := congrArg List.length heq
      omega
    have hout_pos : 1 ≤ (steps_all.map (·.wOut)).flatten.length := by
      cases hs : steps_all with
      | nil => exact absurd hs hsteps_ne
      | cons st _ =>
        simp only [List.map_cons, List.flatten_cons, List.length_append]
        have := List.length_pos_iff.mpr st.hwOut_ne; omega
    omega
  -- Define Y : Nat → ℝ from steps_all
  let E_tot := steps_all.length
  let Y : Nat → ℝ := fun e =>
    if e = 0 then 0
    else match steps_all[e - 1]? with
      | some st => st.yEv
      | none => D.L
  -- General conversion lemma: walk along ANY suffix of `steps_all` maintaining exact tracking of `bEv`, `closed_id`, `F_id`!
  have hwalk : ∀ (rem : List (GeoStep D)) (F_id closed_id : List (Fin n)) (E : Nat)
      (bEv : Fin n → Nat) (closedTiles : List Tile) (dead_rem : List (Fin n)),
      E + rem.length = E_tot →
      (∀ t (ht : t < rem.length), steps_all[E + t]? = some (rem[t]'ht)) →
      ValidGeoRun D F_id (slice km) dead_rem rem →
      F_id.Nodup →
      (∀ i ∈ F_id, bEv i ≤ E ∧ Y (bEv i) = D.yLo i) →
      (∀ i ∈ F_id, i ∉ closed_id) →
      closed_id.Nodup →
      closedTiles.length = closed_id.length →
      (∀ t ∈ closedTiles, ∃ i ∈ closed_id, t.isDown = D.isDown i ∧ t.birth ≤ E ∧
        1 ≤ t.death ∧ t.death ≤ E ∧ Y t.birth = D.yLo i ∧ Y t.death = D.yHi i) →
      -- Stronger: closedTiles is literally closed_id.map (fun i => ⟨D.isDown i, bEv i, dEv i⟩)!
      (∃ dEv : Fin n → Nat,
        closedTiles = closed_id.map (fun i => ⟨D.isDown i, bEv i, dEv i⟩) ∧
        (∀ i ∈ closed_id, bEv i ≤ E ∧ 1 ≤ dEv i ∧ dEv i ≤ E ∧ Y (bEv i) = D.yLo i ∧ Y (dEv i) = D.yHi i) ∧
        (∀ e, 1 ≤ e → e ≤ E →
          ((closed_id.filter (fun i => D.isDown i && dEv i == e)).map D.side).sum =
          (((F_id ++ closed_id).filter (fun i => !D.isDown i && bEv i == e)).map D.side).sum) ∧
        (((F_id ++ closed_id).filter (fun i => !D.isDown i && bEv i == 0)).map D.side).sum = D.L) →
      (∀ i ∈ F_id ++ closed_id, ∀ st ∈ rem, i ∉ st.wOut) →
      (rem.map (·.wOut)).flatten.Nodup →
      (F_id ++ closed_id).length + (rem.map (·.wOut)).flatten.length = n →
      (∀ i : Fin n, i ∈ F_id ++ closed_id ∨ i ∈ (rem.map (·.wOut)).flatten) →
      -- F_id always starts with an UP tile!
      (∀ (hne : F_id ≠ []), D.isDown (F_id.head hne) = false) →
      ValidRawSeq n (F_id.map (fun i => (D.isDown i, bEv i))) closedTiles
        (F_id.length + closed_id.length) E Y (rem.map (fun st => ⟨st.l, st.r, st.wOut.length⟩)) := by
    intro rem
    induction rem with
    | nil =>
      intro F_id closed_id E bEv closedTiles dead_rem hE_eq _ hrun hF_nd hF_b hF_disj hC_nd
        _ _ hdata _ _ hlen_sum hall_cov hF_up1
      cases hrun
      obtain ⟨dEv, hCT_eq, hC_inv, hC_eqe, hC_eq0⟩ := hdata
      have hE_tot : E = E_tot := by simpa using hE_eq
      obtain ⟨iTop, hiTop_eq⟩ := List.length_eq_one_iff.mp hslice_last_len1
      have hlen_n : (slice km).length + closed_id.length = n := by
        simpa [List.length_append] using hlen_sum
      rw [hiTop_eq] at hF_b hF_disj hC_eqe hC_eq0 hlen_n hall_cov hF_up1 ⊢
      simp only [List.map_cons, List.map_nil]
      rw [hlen_n]
      apply ValidRawSeq.done
      -- Prove ValidLeaf (⟨D.isDown iTop, bEv iTop, E + 1⟩ :: closedTiles) E Y!
      have hiTop_up : D.isDown iTop = false := by
        have := (hslice_global km).1; simpa [hiTop_eq] using this
      have hiTop_b := hF_b iTop (List.mem_cons_self ..)
      have hiTop_yHi : D.yHi iTop = D.L := by
        have ha := (Finset.mem_filter.mp ((hslice_mem km iTop).mp (by simp [hiTop_eq]))).2
        have hkm1 : km.1 + 1 = m := by dsimp [km]; omega
        rw [hkm1, h_last] at ha
        exact le_antisymm (D.yLo_nonneg_and_yHi_le_L iTop).2 ha.2
      have hY0 : Y 0 = 0 := by simp [Y]
      have hYE1 : Y (E + 1) = D.L := by
        have hnone : steps_all[E]? = none := List.getElem?_eq_none (by omega)
        simp [Y, hnone]
      -- Combine iTop :: closed_id with extended death function dEv'
      let dEv' : Fin n → Nat := fun i => if i = iTop then E + 1 else dEv i
      let allIds : List (Fin n) := iTop :: closed_id
      have hallIds_nd : allIds.Nodup := List.nodup_cons.mpr ⟨hF_disj iTop (List.mem_cons_self ..), hC_nd⟩
      have hallTiles_eq : (⟨D.isDown iTop, bEv iTop, E + 1⟩ :: closedTiles) =
          allIds.map (fun i => ⟨D.isDown i, bEv i, dEv' i⟩) := by
        rw [hCT_eq]; simp only [allIds, List.map_cons, dEv', ↓reduceIte]
        congr 1
        refine List.map_congr_left fun i hi => ?_
        have hne : i ≠ iTop := fun h => hF_disj iTop (List.mem_cons_self ..) (h ▸ hi)
        simp [hne]
      have hall_inv : ∀ i ∈ allIds,
          bEv i ≤ E ∧ dEv' i ≤ E + 1 ∧ (D.isDown i = true → 1 ≤ dEv' i ∧ dEv' i ≤ E) ∧
          Y (bEv i) = D.yLo i ∧ Y (dEv' i) = D.yHi i := by
        intro i hi
        simp only [allIds, List.mem_cons] at hi
        rcases hi with rfl | hiC
        · refine ⟨hiTop_b.1, by simp [dEv'], fun hd => by rw [hiTop_up] at hd; simp at hd, hiTop_b.2, ?_⟩
          simp [dEv', hYE1, hiTop_yHi]
        · have hne : i ≠ iTop := fun h => hF_disj iTop (List.mem_cons_self ..) (h ▸ hiC)
          have hc := hC_inv i hiC
          simp only [dEv', if_neg hne]
          exact ⟨hc.1, by omega, fun _ => ⟨hc.2.1, hc.2.2.1⟩, hc.2.2.2.1, hc.2.2.2.2⟩
      rw [hallTiles_eq]
      refine ⟨by rw [hY0, hYE1]; exact D.hL, ?_, ?_, ?_, ?_⟩
      · intro t ht
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
        have hinv := hall_inv i hi
        rw [hinv.2.2.2.1, hinv.2.2.2.2]; exact D.yLo_lt_yHi i
      · intro t ht
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
        have hinv := hall_inv i hi
        exact ⟨hinv.1, hinv.2.1, hinv.2.2.1⟩
      · rw [← pairwisePerf_iff_hperf]
        unfold PairwisePerf
        rw [List.pairwise_map]
        refine (List.nodup_iff_pairwise_ne.mp hallIds_nd).imp_of_mem ?_
        intro i j hi hj hij hsame heq
        have hi' := hall_inv i hi
        have hj' := hall_inv j hj
        rw [hi'.2.2.2.1, hi'.2.2.2.2, hj'.2.2.2.1, hj'.2.2.2.2, D.yHi_sub_yLo, D.yHi_sub_yLo] at heq
        have hd_eq : (D.d i : ℝ) = (D.d j : ℝ) := by
          dsimp only at hsame
          rw [D.d_eq_signed i, D.d_eq_signed j, hsame, heq]
        exact hij (D.hd_inj (Int.cast_injective hd_eq))
      · intro e he
        unfold eqVal
        by_cases he0 : e = 0
        · subst he0
          simp only [beq_self_eq_true, ↓reduceIte, hY0, hYE1, sub_zero]
          rw [List.filter_map, List.map_map]
          have hfilt_eq : (allIds.filter ((fun t : Tile => !t.isDown && t.birth == 0) ∘
              fun i => ⟨D.isDown i, bEv i, dEv' i⟩)) =
              ([iTop] ++ closed_id).filter (fun i => !D.isDown i && bEv i == 0) := rfl
          rw [hfilt_eq]
          have hmap_eq : (([iTop] ++ closed_id).filter (fun i => !D.isDown i && bEv i == 0)).map
              ((fun t : Tile => Y t.death) ∘ fun i => ⟨D.isDown i, bEv i, dEv' i⟩) =
              (([iTop] ++ closed_id).filter (fun i => !D.isDown i && bEv i == 0)).map D.side := by
            refine List.map_congr_left fun i hi => ?_
            have hmem := List.mem_filter.mp hi
            have hb0 : bEv i = 0 := by simp at hmem; exact hmem.2.2
            have hinv := hall_inv i hmem.1
            have hyl0 : D.yLo i = 0 := by rw [← hinv.2.2.2.1, hb0, hY0]
            simp only [Function.comp_apply, sub_zero, hinv.2.2.2.2]
            linarith [D.yHi_sub_yLo i]
          rw [hmap_eq, hC_eq0, sub_self]
        · simp only [beq_iff_eq, he0, ↓reduceIte]
          have he1 : 1 ≤ e := by omega
          have h_eq := hC_eqe e he1 he
          rw [List.filter_map, List.filter_map, List.map_map, List.map_map]
          have hL_filt : allIds.filter ((fun t : Tile => t.isDown && t.death == e) ∘
              fun i => ⟨D.isDown i, bEv i, dEv' i⟩) =
              closed_id.filter (fun i => D.isDown i && dEv i == e) := by
            simp only [allIds, List.filter_cons, Function.comp_apply, hiTop_up, Bool.false_and,
              Bool.false_eq_true, ↓reduceIte]
            refine List.filter_congr fun i hi => ?_
            have hne : i ≠ iTop := fun h => hF_disj iTop (List.mem_cons_self ..) (h ▸ hi)
            simp [dEv', hne]
          have hL_map : (closed_id.filter (fun i => D.isDown i && dEv i == e)).map
              ((fun t : Tile => Y e - Y t.birth) ∘ fun i => ⟨D.isDown i, bEv i, dEv' i⟩) =
              (closed_id.filter (fun i => D.isDown i && dEv i == e)).map D.side := by
            refine List.map_congr_left fun i hi => ?_
            have hmem := List.mem_filter.mp hi
            have hde : dEv i = e := by simp at hmem; exact hmem.2.2
            have hinv := hC_inv i hmem.1
            simp only [Function.comp_apply, ← hde, hinv.2.2.2.1, hinv.2.2.2.2, D.yHi_sub_yLo]
          have hR_filt : allIds.filter ((fun t : Tile => !t.isDown && t.birth == e) ∘
              fun i => ⟨D.isDown i, bEv i, dEv' i⟩) =
              ([iTop] ++ closed_id).filter (fun i => !D.isDown i && bEv i == e) := rfl
          have hR_map : (([iTop] ++ closed_id).filter (fun i => !D.isDown i && bEv i == e)).map
              ((fun t : Tile => Y t.death - Y e) ∘ fun i => ⟨D.isDown i, bEv i, dEv' i⟩) =
              (([iTop] ++ closed_id).filter (fun i => !D.isDown i && bEv i == e)).map D.side := by
            refine List.map_congr_left fun i hi => ?_
            have hmem := List.mem_filter.mp hi
            have hbe : bEv i = e := by simp at hmem; exact hmem.2.2
            have hinv := hall_inv i hmem.1
            simp only [Function.comp_apply, ← hbe, hinv.2.2.2.1, hinv.2.2.2.2, D.yHi_sub_yLo]
          rw [hL_filt, hL_map, hR_filt, hR_map, h_eq, sub_self]
    | cons st rest ih =>
      intro F_id closed_id E bEv closedTiles dead_rem hE_eq hsteps_match hrun hF_nd hF_b hF_disj hC_nd
        hCT_len hCT_inv hdata hdisj_out hout_nd hlen_sum hall_cov hF_up1
      cases hrun with
      | cons _ _ dr _ _ hlr hr hsl hnext =>
        obtain ⟨dEv, hCT_eq, hC_inv, hC_eqe, hC_eq0⟩ := hdata
        have hY_next : Y (E + 1) = st.yEv := by
          have h0 := hsteps_match 0 (by simp)
          simp only [add_zero, List.getElem_cons_zero] at h0
          simp [Y, h0]
        have hF_ge2 : 2 ≤ F_id.length := by
          have hpos : 1 ≤ F_id.length := by omega
          by_contra hlt2
          have hlen1 : F_id.length = 1 := by omega
          have hneF : F_id ≠ [] := by intro h; rw [h] at hlen1; simp at hlen1
          have hup := hF_up1 hneF
          have hwIn_eq : st.wIn = F_id := by
            have hl0 : st.l = 0 := by omega
            have hr0 : st.r = 0 := by omega
            rw [← hsl, hl0, hr0]; simp [hlen1]
          have hdn := st.hwIn_not_U (by rw [hwIn_eq, hlen1])
          have hhd_eq : st.wIn.head st.hwIn_ne = F_id.head hneF := by simp [hwIn_eq]
          rw [hhd_eq, hup] at hdn; simp at hdn
        set F_map := F_id.map (fun i => (D.isDown i, bEv i))
        have hdead_map : (F_map.drop st.l).take (st.r - st.l + 1) = st.wIn.map (fun i => (D.isDown i, bEv i)) := by
          simp only [F_map, ← List.map_drop, ← List.map_take, hsl]
        have hnotU : ∀ x, (F_map.drop st.l).take (st.r - st.l + 1) ≠ [(false, x)] := by
          intro x hx
          rw [hdead_map] at hx
          have hlen1 : st.wIn.length = 1 := by
            have := congrArg List.length hx; simpa using this
          have hdn := st.hwIn_not_U hlen1
          obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen1
          simp [ha] at hdn hx
          rw [hdn] at hx; simp at hx
        have hnodup_dead : hasSameTypeBirth ((F_map.drop st.l).take (st.r - st.l + 1)) = false := by
          rw [hdead_map]
          have hwIn_nd : st.wIn.Nodup := by
            rw [← hsl]; exact hF_nd.drop.take
          have hwIn_sub : ∀ i ∈ st.wIn, i ∈ F_id := fun i hi =>
            List.mem_of_mem_drop (List.mem_of_mem_take (hsl.symm ▸ hi))
          have haux : ∀ xs : List (Fin n), xs.Nodup →
              (∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → D.isDown i = D.isDown j → bEv i ≠ bEv j) →
              hasSameTypeBirth (xs.map (fun i => (D.isDown i, bEv i))) = false := by
            intro xs hnd hne
            induction xs with
            | nil => rfl
            | cons a as ihas =>
              rw [List.nodup_cons] at hnd
              simp only [List.map_cons, hasSameTypeBirth, Bool.or_eq_false_iff]
              constructor
              · rw [List.any_map, List.any_eq_false]
                intro b hb
                simp only [Function.comp_apply, Bool.and_eq_true, beq_iff_eq, not_and]
                intro hsd hbe
                exact hne a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb)
                  (fun h => hnd.1 (h ▸ hb)) hsd.symm hbe.symm
              · exact ihas hnd.2 (fun i hi j hj hij => hne i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj) hij)
          apply haux st.wIn hwIn_nd
          intro i hi j hj hij hsd hbe
          have hbi := hF_b i (hwIn_sub i hi)
          have hbj := hF_b j (hwIn_sub j hj)
          have hyl : D.yLo i = D.yLo j := by rw [← hbi.2, ← hbj.2, hbe]
          have hyh : D.yHi i = D.yHi j := (st.hwIn_yHi i hi).trans (st.hwIn_yHi j hj).symm
          have hs_eq : D.side i = D.side j := by linarith [D.yHi_sub_yLo i, D.yHi_sub_yLo j]
          have hd_eq : (D.d i : ℝ) = (D.d j : ℝ) := by rw [D.d_eq_signed i, D.d_eq_signed j, hsd, hs_eq]
          exact hij (D.hd_inj (Int.cast_injective hd_eq))
        let iFirst := st.wIn.head st.hwIn_ne
        let iLast := st.wIn.getLast st.hwIn_ne
        have hhead_dead : ((F_map.drop st.l).take (st.r - st.l + 1)).head? = some (D.isDown iFirst, bEv iFirst) := by
          rw [hdead_map, List.head?_map, List.head?_eq_some_head st.hwIn_ne]; rfl
        have hlast_dead : ((F_map.drop st.l).take (st.r - st.l + 1)).getLast? = some (D.isDown iLast, bEv iLast) := by
          rw [hdead_map, List.getLast?_map, List.getLast?_eq_some_getLast st.hwIn_ne]; rfl
        have hpar_out := D.alternating_parity_minM st.hwOut_ne st.hwOut_alt st.hwOut_not_D
        rw [← st.hhead_eq, ← st.hlast_eq] at hpar_out
        let F_id' := F_id.take st.l ++ st.wOut ++ F_id.drop (st.r + 1)
        let closed_id' := st.wIn ++ closed_id
        let bEv' : Fin n → Nat := fun i => if i ∈ st.wOut then E + 1 else bEv i
        let dEv' : Fin n → Nat := fun i => if i ∈ st.wIn then E + 1 else dEv i
        have hwOut_disj_FC : ∀ j ∈ st.wOut, j ∉ F_id ++ closed_id := fun j hj hfc =>
          hdisj_out j hfc st (List.mem_cons_self ..) hj
        have hwOut_nd : st.wOut.Nodup := by
          simp only [List.map_cons, List.flatten_cons, List.nodup_append] at hout_nd; exact hout_nd.1
        have hrest_out_nd : (rest.map (·.wOut)).flatten.Nodup := by
          simp only [List.map_cons, List.flatten_cons, List.nodup_append] at hout_nd; exact hout_nd.2.1
        have hwOut_disj_rest : ∀ j ∈ st.wOut, j ∉ (rest.map (·.wOut)).flatten := by
          simp only [List.map_cons, List.flatten_cons, List.nodup_append] at hout_nd
          intro j hj hmem; exact hout_nd.2.2 j hj j hmem rfl
        have hF_split : F_id = F_id.take st.l ++ st.wIn ++ F_id.drop (st.r + 1) := by
          have h2 : F_id.drop st.l = st.wIn ++ F_id.drop (st.r + 1) := by
            have := (List.take_append_drop (st.r - st.l + 1) (F_id.drop st.l)).symm
            rwa [hsl, List.drop_drop, show st.l + (st.r - st.l + 1) = st.r + 1 by omega] at this
          calc F_id = F_id.take st.l ++ F_id.drop st.l := (List.take_append_drop st.l F_id).symm
            _ = F_id.take st.l ++ (st.wIn ++ F_id.drop (st.r + 1)) := by rw [h2]
            _ = F_id.take st.l ++ st.wIn ++ F_id.drop (st.r + 1) := by rw [List.append_assoc]
        have hF_split_nd := hF_nd
        rw [hF_split, List.nodup_append, List.nodup_append] at hF_split_nd
        have hF'_nd : F_id'.Nodup := by
          dsimp [F_id']
          rw [List.nodup_append, List.nodup_append]
          refine ⟨⟨hF_split_nd.1.1, hwOut_nd, fun a ha b hb heq => ?_⟩, hF_split_nd.2.1, fun a ha b hb heq => ?_⟩
          · subst heq; exact hwOut_disj_FC a hb (List.mem_append_left _ (List.mem_of_mem_take ha))
          · subst heq
            rcases List.mem_append.mp ha with ha1 | ha2
            · exact hF_split_nd.2.2 a (List.mem_append_left _ ha1) a hb rfl
            · exact hwOut_disj_FC a ha2 (List.mem_append_left _ (List.mem_of_mem_drop hb))
        have hC'_nd : closed_id'.Nodup := by
          dsimp [closed_id']
          rw [List.nodup_append]
          refine ⟨hF_split_nd.1.2.1, hC_nd, fun a ha b hb heq => ?_⟩
          subst heq
          exact hF_disj a (by rw [hF_split]; simp [ha]) hb
        have hF'_disj_C' : ∀ i ∈ F_id', i ∉ closed_id' := by
          intro i hi hci
          simp only [F_id', closed_id', List.mem_append] at hi hci
          rcases hci with hwin | hc
          · rcases hi with (ht | hout) | hd
            · exact hF_split_nd.1.2.2 i ht i hwin rfl
            · exact hwOut_disj_FC i hout (List.mem_append_left _ (by rw [hF_split]; simp [hwin]))
            · exact hF_split_nd.2.2 i (List.mem_append_right _ hwin) i hd rfl
          · rcases hi with (ht | hout) | hd
            · exact hF_disj i (List.mem_of_mem_take ht) hc
            · exact hwOut_disj_FC i hout (List.mem_append_right _ hc)
            · exact hF_disj i (List.mem_of_mem_drop hd) hc
        have hlen_FC' : F_id'.length + closed_id'.length = F_id.length + closed_id.length + st.wOut.length := by
          have hwIn_len : st.wIn.length = st.r - st.l + 1 := by
            rw [← hsl, List.length_take, List.length_drop]; omega
          simp only [F_id', closed_id', List.length_append, List.length_take, List.length_drop, hwIn_len]
          omega
        have hlen_le_n : F_id.length + closed_id.length + st.wOut.length ≤ n := by
          simp only [List.map_cons, List.flatten_cons, List.length_append] at hlen_sum
          omega
        simp only [List.map_cons]
        refine ValidRawSeq.step F_map closedTiles (F_id.length + closed_id.length) E Y
          ⟨st.l, st.r, st.wOut.length⟩ (rest.map (fun s => ⟨s.l, s.r, s.wOut.length⟩))
          (D.isDown iFirst) (D.isDown iLast) (bEv iFirst) (bEv iLast)
          (by simpa [F_map] using hF_ge2) hlr (by simpa [F_map] using hr)
          hnotU hnodup_dead hhead_dead hlast_dead hpar_out.1 hpar_out.2 hlen_le_n ?_
        have hF'_map : F_map.take st.l ++ mkNewF (D.isDown iFirst) (E + 1) st.wOut.length ++ F_map.drop (st.r + 1) =
            F_id'.map (fun i => (D.isDown i, bEv' i)) := by
          simp only [F_map, F_id', List.map_append]
          rw [← List.map_take, ← List.map_drop]
          have h1 : (F_id.take st.l).map (fun i => (D.isDown i, bEv i)) =
              (F_id.take st.l).map (fun i => (D.isDown i, bEv' i)) :=
            List.map_congr_left fun i hi => by
              have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_left _ (List.mem_of_mem_take hi))
              simp [bEv', hnot]
          have h2 : (F_id.drop (st.r + 1)).map (fun i => (D.isDown i, bEv i)) =
              (F_id.drop (st.r + 1)).map (fun i => (D.isDown i, bEv' i)) :=
            List.map_congr_left fun i hi => by
              have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_left _ (List.mem_of_mem_drop hi))
              simp [bEv', hnot]
          have h3 : st.wOut.map (fun i => (D.isDown i, bEv' i)) =
              mkNewF (D.isDown iFirst) (E + 1) st.wOut.length := by
            have := D.mkNewF_of_alternating (E + 1) (bFn := bEv') (fun j hj => by simp [bEv', hj])
              st.hwOut_alt st.hwOut_ne
            simpa [iFirst, st.hhead_eq] using this
          rw [h1, h2, h3]
        have hC'_tiles : prependDead (E + 1) ((F_map.drop st.l).take (st.r - st.l + 1)) closedTiles =
            closed_id'.map (fun i => ⟨D.isDown i, bEv' i, dEv' i⟩) := by
          rw [hdead_map, prependDead_eq, hCT_eq, List.map_map]
          simp only [closed_id', List.map_append]
          congr 1
          · refine List.map_congr_left fun i hi => ?_
            have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_left _ (by rw [hF_split]; simp [hi]))
            simp [bEv', dEv', hnot, hi]
          · refine List.map_congr_left fun i hi => ?_
            have hnot1 : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_right _ hi)
            have hnot2 : i ∉ st.wIn := fun h => hF_disj i (by rw [hF_split]; simp [h]) hi
            simp [bEv', dEv', hnot1, hnot2]
        rw [hF'_map, ← hlen_FC']
        have hFC'_perm : (F_id' ++ closed_id').Perm (st.wOut ++ (F_id ++ closed_id)) := by
          dsimp [F_id', closed_id']
          have h1 : ((F_id.take st.l ++ st.wOut ++ F_id.drop (st.r + 1)) ++ (st.wIn ++ closed_id)).Perm
              (st.wOut ++ ((F_id.take st.l ++ st.wIn ++ F_id.drop (st.r + 1)) ++ closed_id)) := by
            simp only [List.append_assoc]
            have ha : (F_id.take st.l ++ (st.wOut ++ (F_id.drop (st.r + 1) ++ (st.wIn ++ closed_id)))).Perm
                (st.wOut ++ (F_id.take st.l ++ (F_id.drop (st.r + 1) ++ (st.wIn ++ closed_id)))) := by
              rw [← List.append_assoc (F_id.take st.l), ← List.append_assoc st.wOut]
              exact List.Perm.append_right _ List.perm_append_comm
            have hb : (st.wOut ++ (F_id.take st.l ++ (F_id.drop (st.r + 1) ++ (st.wIn ++ closed_id)))).Perm
                (st.wOut ++ (F_id.take st.l ++ (st.wIn ++ (F_id.drop (st.r + 1) ++ closed_id)))) := by
              apply List.Perm.append_left
              apply List.Perm.append_left
              rw [← List.append_assoc (F_id.drop (st.r + 1)), ← List.append_assoc st.wIn]
              exact List.Perm.append_right _ List.perm_append_comm
            exact ha.trans hb
          rwa [← hF_split] at h1
        apply ih F_id' closed_id' (E + 1) bEv' _ dr (by simp at hE_eq; omega)
          (fun t ht => by have := hsteps_match (t + 1) (by simp; omega); simpa [add_assoc, add_comm 1 t] using this)
          hnext hF'_nd
        · intro i hi
          simp only [F_id', List.mem_append] at hi
          rcases hi with (ht | hout) | hd
          · have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_left _ (List.mem_of_mem_take ht))
            have hb := hF_b i (List.mem_of_mem_take ht)
            simp [bEv', hnot, Nat.le_succ_of_le hb.1, hb.2]
          · simp [bEv', hout, hY_next, st.hwOut_yLo i hout]
          · have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_left _ (List.mem_of_mem_drop hd))
            have hb := hF_b i (List.mem_of_mem_drop hd)
            simp [bEv', hnot, Nat.le_succ_of_le hb.1, hb.2]
        · exact hF'_disj_C'
        · exact hC'_nd
        · rw [hC'_tiles, List.length_map]
        · intro t ht; rw [hC'_tiles] at ht; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
          refine ⟨i, hi, rfl, ?_⟩
          simp only [closed_id', List.mem_append] at hi
          rcases hi with hwin | hc
          · have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_left _ (by rw [hF_split]; simp [hwin]))
            have hb := hF_b i (by rw [hF_split]; simp [hwin])
            simp [bEv', dEv', hnot, hwin, Nat.le_succ_of_le hb.1, hb.2, hY_next, st.hwIn_yHi i hwin]
          · have hnot1 : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_right _ hc)
            have hnot2 : i ∉ st.wIn := fun h => hF_disj i (by rw [hF_split]; simp [h]) hc
            have hci := hC_inv i hc
            simp [bEv', dEv', hnot1, hnot2, Nat.le_succ_of_le hci.1, hci.2.1, Nat.le_succ_of_le hci.2.2.1,
              hci.2.2.2.1, hci.2.2.2.2]
        · refine ⟨dEv', hC'_tiles, ?_, ?_, ?_⟩
          · intro i hi
            simp only [closed_id', List.mem_append] at hi
            rcases hi with hwin | hc
            · have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_left _ (by rw [hF_split]; simp [hwin]))
              have hb := hF_b i (by rw [hF_split]; simp [hwin])
              simp [bEv', dEv', hnot, hwin, Nat.le_succ_of_le hb.1, hb.2, hY_next, st.hwIn_yHi i hwin]
            · have hnot1 : i ∉ st.wOut := fun h => hwOut_disj_FC i h (List.mem_append_right _ hc)
              have hnot2 : i ∉ st.wIn := fun h => hF_disj i (by rw [hF_split]; simp [h]) hc
              have hci := hC_inv i hc
              simp [bEv', dEv', hnot1, hnot2, Nat.le_succ_of_le hci.1, hci.2.1, Nat.le_succ_of_le hci.2.2.1,
                hci.2.2.2.1, hci.2.2.2.2]
          · intro e he1 he2
            rw [((hFC'_perm.filter (fun i => !D.isDown i && bEv' i == e)).map D.side).sum_eq]
            by_cases heE : e = E + 1
            · subst heE
              have hL_eq : closed_id'.filter (fun i => D.isDown i && dEv' i == E + 1) =
                  st.wIn.filter (fun i => D.isDown i) := by
                simp only [closed_id', List.filter_append]
                have h1 : st.wIn.filter (fun i => D.isDown i && dEv' i == E + 1) = st.wIn.filter (fun i => D.isDown i) :=
                  List.filter_congr fun i hi => by simp [dEv', hi]
                have h2 : closed_id.filter (fun i => D.isDown i && dEv' i == E + 1) = [] :=
                  List.filter_eq_nil_iff.mpr fun i hi => by
                    have hnot : i ∉ st.wIn := fun h => hF_disj i (by rw [hF_split]; simp [h]) hi
                    have hci := hC_inv i hi
                    simp only [dEv', if_neg hnot, Bool.and_eq_true, beq_iff_eq, not_and]; omega
                rw [h1, h2, List.append_nil]
              have hR_eq : (st.wOut ++ (F_id ++ closed_id)).filter (fun i => !D.isDown i && bEv' i == E + 1) =
                  st.wOut.filter (fun i => !D.isDown i) := by
                rw [List.filter_append]
                have h1 : st.wOut.filter (fun i => !D.isDown i && bEv' i == E + 1) = st.wOut.filter (fun i => !D.isDown i) :=
                  List.filter_congr fun i hi => by simp [bEv', hi]
                have h2 : (F_id ++ closed_id).filter (fun i => !D.isDown i && bEv' i == E + 1) = [] :=
                  List.filter_eq_nil_iff.mpr fun i hi => by
                    have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h hi
                    have hle : bEv i ≤ E := by
                      rcases List.mem_append.mp hi with hf | hc
                      · exact (hF_b i hf).1
                      · exact (hC_inv i hc).1
                    simp only [bEv', if_neg hnot, Bool.and_eq_true, beq_iff_eq, not_and]; omega
                rw [h1, h2, List.append_nil]
              rw [hL_eq, hR_eq, st.hwidth_eq]
            · have he_le : e ≤ E := by omega
              have hL_eq : closed_id'.filter (fun i => D.isDown i && dEv' i == e) =
                  closed_id.filter (fun i => D.isDown i && dEv i == e) := by
                simp only [closed_id', List.filter_append]
                have h1 : st.wIn.filter (fun i => D.isDown i && dEv' i == e) = [] :=
                  List.filter_eq_nil_iff.mpr fun i hi => by
                    simp only [dEv', if_pos hi, Bool.and_eq_true, beq_iff_eq, not_and]; omega
                have h2 : closed_id.filter (fun i => D.isDown i && dEv' i == e) =
                    closed_id.filter (fun i => D.isDown i && dEv i == e) :=
                  List.filter_congr fun i hi => by
                    have hnot : i ∉ st.wIn := fun h => hF_disj i (by rw [hF_split]; simp [h]) hi
                    simp [dEv', hnot]
                rw [h1, h2, List.nil_append]
              have hR_eq : (st.wOut ++ (F_id ++ closed_id)).filter (fun i => !D.isDown i && bEv' i == e) =
                  (F_id ++ closed_id).filter (fun i => !D.isDown i && bEv i == e) := by
                rw [List.filter_append]
                have h1 : st.wOut.filter (fun i => !D.isDown i && bEv' i == e) = [] :=
                  List.filter_eq_nil_iff.mpr fun i hi => by
                    simp only [bEv', if_pos hi, Bool.and_eq_true, beq_iff_eq, not_and]; omega
                have h2 : (F_id ++ closed_id).filter (fun i => !D.isDown i && bEv' i == e) =
                    (F_id ++ closed_id).filter (fun i => !D.isDown i && bEv i == e) :=
                  List.filter_congr fun i hi => by
                    have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h hi
                    simp [bEv', hnot]
                rw [h1, h2, List.nil_append]
              rw [hL_eq, hR_eq, hC_eqe e he1 he_le]
          · rw [((hFC'_perm.filter (fun i => !D.isDown i && bEv' i == 0)).map D.side).sum_eq]
            rw [List.filter_append]
            have h1 : st.wOut.filter (fun i => !D.isDown i && bEv' i == 0) = [] :=
              List.filter_eq_nil_iff.mpr fun i hi => by simp [bEv', hi]
            have h2 : (F_id ++ closed_id).filter (fun i => !D.isDown i && bEv' i == 0) =
                (F_id ++ closed_id).filter (fun i => !D.isDown i && bEv i == 0) :=
              List.filter_congr fun i hi => by
                have hnot : i ∉ st.wOut := fun h => hwOut_disj_FC i h hi
                simp [bEv', hnot]
            rw [h1, h2, List.nil_append, hC_eq0]
        · intro i hi st2 hst2 hi_out
          have hi' := hFC'_perm.mem_iff.mp hi
          rcases List.mem_append.mp hi' with hout | hfc
          · exact hwOut_disj_rest i hout (List.mem_flatten.mpr ⟨st2.wOut, List.mem_map.mpr ⟨st2, hst2, rfl⟩, hi_out⟩)
          · exact hdisj_out i hfc st2 (List.mem_cons_of_mem _ hst2) hi_out
        · exact hrest_out_nd
        · simp only [List.length_append] at hlen_sum ⊢
          simp only [List.map_cons, List.flatten_cons, List.length_append] at hlen_sum
          omega
        · intro i
          rcases hall_cov i with hfc | hout
          · exact Or.inl (hFC'_perm.mem_iff.mpr (List.mem_append_right _ hfc))
          · simp only [List.map_cons, List.flatten_cons, List.mem_append] at hout
            rcases hout with h1 | h2
            · exact Or.inl (hFC'_perm.mem_iff.mpr (List.mem_append_left _ h1))
            · exact Or.inr h2
        · intro hneF'
          by_cases hl0 : st.l = 0
          · have hhd_eq : F_id'.head hneF' = st.wOut.head st.hwOut_ne := by
              simp only [F_id', hl0, List.take_zero, List.nil_append]
              exact List.head_append_of_ne_nil st.hwOut_ne
            have hF_ne : F_id ≠ [] := by intro h; rw [h] at hF_ge2; simp at hF_ge2
            have hhd_in : F_id.head hF_ne = st.wIn.head st.hwIn_ne := by
              have hsp : F_id = st.wIn ++ F_id.drop (st.r + 1) := by
                have := hF_split; rw [hl0, List.take_zero, List.nil_append] at this; exact this
              rw [list_head_eq_of_eq hsp hF_ne (by rw [← hsp]; exact hF_ne)]
              exact List.head_append_of_ne_nil st.hwIn_ne
            rw [hhd_eq, ← st.hhead_eq, ← hhd_in]
            exact hF_up1 hF_ne
          · have htake_ne : F_id.take st.l ≠ [] := by
              intro h; have := congrArg List.length h; simp only [List.length_take, List.length_nil] at this; omega
            have hhd_eq : F_id'.head hneF' = (F_id.take st.l).head htake_ne := by
              have hF'_assoc : F_id' = F_id.take st.l ++ (st.wOut ++ F_id.drop (st.r + 1)) := by
                dsimp [F_id']; rw [List.append_assoc]
              rw [list_head_eq_of_eq hF'_assoc hneF' (by rw [← hF'_assoc]; exact hneF')]
              exact List.head_append_of_ne_nil htake_ne
            have hF_ne : F_id ≠ [] := by intro h; rw [h] at hF_ge2; simp at hF_ge2
            have hhd_take : (F_id.take st.l).head htake_ne = F_id.head hF_ne :=
              list_head_take (by omega) hF_ne htake_ne
            rw [hhd_eq, hhd_take]; exact hF_up1 hF_ne
  -- Invoke hwalk at E = 0, F_id = slice k0, closed_id = []!
  have hslice0_yLo : ∀ i ∈ slice k0, D.yLo i = 0 := by
    intro i hi
    have ha := (Finset.mem_filter.mp ((hslice_mem k0 i).mp hi)).2
    rw [h_zero] at ha
    exact le_antisymm ha.1 (D.yLo_nonneg_and_yHi_le_L i).1
  have hslice0_sum : ((slice k0 |>.filter (fun i => !D.isDown i)).map D.side).sum = D.L := by
    have htel := chain_telescope (fun i => D.xL i 0) (fun i => D.xR i 0)
      ((hslice_global k0).2.2.2.2.imp (fun _ _ p => p.2 0)) (hslice_ne k0)
    rw [(hslice_global k0).2.2.2.1 0, (hslice_global k0).2.1 0, sub_zero, sub_zero] at htel
    rw [← D.sum_widths_yLo_eq hslice0_yLo]; exact htel
  have hstart_walk := hwalk steps_all (slice k0) [] 0 (fun _ => 0) [] dead_all
    (by simp [E_tot])
    (fun t ht => by simp [List.getElem?_eq_getElem ht])
    hrun_all (hslice_nd k0)
    (fun i hi => ⟨le_rfl, by simp [Y, hslice0_yLo i hi]⟩)
    (fun _ _ => by simp)
    List.nodup_nil rfl (fun _ h => by simp at h)
    ⟨fun _ => 0, rfl, fun _ h => by simp at h, fun e he1 he2 => by omega,
      by simpa [List.append_nil] using hslice0_sum⟩
    (fun i hi st hst hi_out => by
      simp only [List.append_nil] at hi
      have h1 := hslice0_yLo i hi
      have h2 := (hout_all_mem i).mp (List.mem_flatten.mpr ⟨st.wOut, List.mem_map.mpr ⟨st, hst, rfl⟩, hi_out⟩)
      linarith)
    hout_all_nd
    (by simpa [List.append_nil] using htot_len)
    (fun i => by
      have hm := hperm_all.mem_iff.mp (hall_mem_km i)
      simpa [List.append_nil, List.mem_append] using hm)
    (fun _ => (hslice_global k0).1)
  have hmap_k0 : (slice k0).map (fun i => (D.isDown i, 0)) = mkNewF false 0 (2 * u0 - 1) := by
    have := D.mkNewF_of_alternating 0 (bFn := fun _ => 0) (fun _ _ => rfl)
      ((hslice_global k0).2.2.2.2.imp (fun _ _ h => h.1)) (hslice_ne k0)
    rw [(hslice_global k0).1, ← hu0_len] at this
    exact this
  refine ⟨u0, Y, steps_all.map (fun st => ⟨st.l, st.r, st.wOut.length⟩), hu0_ge2, hu0_le, ?_⟩
  simpa [hmap_k0, hu0_len] using hstart_walk

end ObliqueDissection
end OMA.P_oeis_a290653_Part3A


-- ============================================================
-- Bridge: HasPerfectDissection n -> ObliqueDissection n -> ValidTrace -> False (for 2 <= n <= 14)
-- ============================================================

namespace OMA.P_oeis_a290653_Bridge

open OMA.S_oeis_a290653
open OMA.P_oeis_a290653_Part2
open OMA.P_oeis_a290653_Part3A

lemma hasPerfectDissection_to_oblique {n : ℕ} (h : HasPerfectDissection n) :
    Nonempty (ObliqueDissection n) := by
  obtain ⟨L, S, s, T, hS, hT, hcover, hdisj, hperf⟩ := h
  obtain ⟨pS, uS, huS, hS_eq⟩ := equilateral_oriented hS
  have hL : 0 < L := hS.1
  have halign := geometric_alignment n L S s T hS hT hcover hdisj
  choose d v hd_abs hT_img using halign
  have hd_nz : ∀ i, d i ≠ 0 := by
    intro i hd0
    have hs_pos : (0 : ℝ) < (s i : ℝ) := (hT i).1
    have hs0 : s i = 0 := by rw [← hd_abs i, hd0]; rfl
    rw [hs0] at hs_pos; simp at hs_pos
  have hd_inj : Function.Injective d := by
    intro i j hij
    by_contra hne
    have heq : T j = (fun x => x + (v j - v i)) '' T i := by
      rw [hT_img j, hT_img i, hij, Set.image_image]
      refine Set.image_congr fun x _ => ?_
      abel
    exact hperf i j hne (v j - v i) heq
  let Φ : (ℝ × ℝ) ≃ₜ Plane :=
    { toFun := fun p => pS + p.1 • uS + p.2 • R60 uS
      invFun := fun z => basisCoords uS (z - pS)
      left_inv := fun p => by
        have hsub : pS + p.1 • uS + p.2 • R60 uS - pS = p.1 • uS + p.2 • R60 uS := by abel
        dsimp only; rw [hsub, basisCoords_unique uS huS p.1 p.2]
      right_inv := fun z => by
        have hrep := basisCoords_eq uS (z - pS) huS
        calc pS + (basisCoords uS (z - pS)).1 • uS + (basisCoords uS (z - pS)).2 • R60 uS
            = pS + ((basisCoords uS (z - pS)).1 • uS + (basisCoords uS (z - pS)).2 • R60 uS) := by abel
          _ = pS + (z - pS) := by rw [← hrep]
          _ = z := by abel
      continuous_toFun := by fun_prop
      continuous_invFun := (continuous_basisCoords uS).comp (continuous_id.sub continuous_const) }
  have hS_pre : Φ ⁻¹' S = obOuter L := by
    ext p
    simp only [Set.mem_preimage, hS_eq, hull_eq_coords pS uS huS L hL, Set.mem_setOf_eq, obOuter]
    have hbc : basisCoords uS (Φ p - pS) = p := Φ.left_inv p
    rw [hbc]
  let ab : Fin n → ℝ × ℝ := fun i => Φ.symm (((d i : ℝ) / L) • pS + v i)
  let a : Fin n → ℝ := fun i => (ab i).1
  let b : Fin n → ℝ := fun i => (ab i).2
  have hT_pre : ∀ i : Fin n, Φ ⁻¹' (T i) = obTile a b d i := by
    intro i
    let c : ℝ := (d i : ℝ) / L
    have hc_ne : c ≠ 0 := div_ne_zero (by exact_mod_cast hd_nz i) hL.ne'
    have hab_eq : Φ (a i, b i) = c • pS + v i := Φ.apply_symm_apply _
    have hΦ_aff : ∀ q : ℝ × ℝ, c • Φ q + v i = Φ (a i + c * q.1, b i + c * q.2) := by
      intro q
      have h1 : Φ (a i, b i) = pS + a i • uS + b i • R60 uS := rfl
      have h2 : Φ (a i + c * q.1, b i + c * q.2) = pS + (a i + c * q.1) • uS + (b i + c * q.2) • R60 uS := rfl
      have h3 : Φ q = pS + q.1 • uS + q.2 • R60 uS := rfl
      rw [h2, h3, smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]
      calc c • pS + (c * q.1) • uS + (c * q.2) • R60 uS + v i
          = (c • pS + v i) + (c * q.1) • uS + (c * q.2) • R60 uS := by abel
        _ = (pS + a i • uS + b i • R60 uS) + (c * q.1) • uS + (c * q.2) • R60 uS := by rw [← hab_eq, h1]
        _ = pS + (a i • uS + (c * q.1) • uS) + (b i • R60 uS + (c * q.2) • R60 uS) := by abel
    ext p
    simp only [Set.mem_preimage, hT_img i, Set.mem_image]
    have hiff1 : (∃ x ∈ S, c • x + v i = Φ p) ↔
        (∃ q ∈ obOuter L, a i + c * q.1 = p.1 ∧ b i + c * q.2 = p.2) := by
      constructor
      · rintro ⟨x, hx, hxe⟩
        refine ⟨Φ.symm x, ?_, ?_⟩
        · rw [← hS_pre]; simpa using hx
        · have hΦx : Φ (Φ.symm x) = x := Φ.apply_symm_apply x
          rw [← hΦx, hΦ_aff] at hxe
          have hpq := Φ.injective hxe
          exact ⟨congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩
      · rintro ⟨q, hq, hq1, hq2⟩
        refine ⟨Φ q, ?_, ?_⟩
        · rw [← hS_pre] at hq; exact hq
        · rw [hΦ_aff]; congr 1; exact Prod.ext hq1 hq2
    rw [hiff1]
    have hiff2 : (∃ q ∈ obOuter L, a i + c * q.1 = p.1 ∧ b i + c * q.2 = p.2) ↔
        0 ≤ (p.1 - a i) / c ∧ 0 ≤ (p.2 - b i) / c ∧ (p.1 - a i) / c + (p.2 - b i) / c ≤ L := by
      constructor
      · rintro ⟨q, ⟨hq1, hq2, hq3⟩, he1, he2⟩
        have h1 : (p.1 - a i) / c = q.1 := by field_simp [hc_ne]; linarith
        have h2 : (p.2 - b i) / c = q.2 := by field_simp [hc_ne]; linarith
        rw [h1, h2]; exact ⟨hq1, hq2, hq3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨((p.1 - a i) / c, (p.2 - b i) / c), ⟨h1, h2, h3⟩, ?_, ?_⟩
        · field_simp [hc_ne]; ring
        · field_simp [hc_ne]; ring
    rw [hiff2]
    unfold obTile
    have hcL : c * L = (d i : ℝ) := div_mul_cancel₀ (d i : ℝ) hL.ne'
    by_cases hpos : 0 < d i
    · have hc_pos : 0 < c := div_pos (by exact_mod_cast hpos) hL
      simp only [if_pos hpos, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hm1 : 0 ≤ p.1 - a i := by
          have := mul_nonneg h1 hc_pos.le; rwa [div_mul_cancel₀ _ hc_ne] at this
        have hm2 : 0 ≤ p.2 - b i := by
          have := mul_nonneg h2 hc_pos.le; rwa [div_mul_cancel₀ _ hc_ne] at this
        have hm3 : (p.1 - a i) + (p.2 - b i) ≤ c * L := by
          have := mul_le_mul_of_nonneg_left h3 hc_pos.le
          rw [mul_add, mul_div_cancel₀ _ hc_ne, mul_div_cancel₀ _ hc_ne] at this; exact this
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨div_nonneg (by linarith) hc_pos.le, div_nonneg (by linarith) hc_pos.le, ?_⟩
        rw [← add_div, div_le_iff₀ hc_pos]; linarith
    · have hd_neg : (d i : ℝ) < 0 := by have := hd_nz i; exact_mod_cast (show d i < 0 by omega)
      have hc_neg : c < 0 := div_neg_of_neg_of_pos hd_neg hL
      simp only [if_neg hpos, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        have hm1 : p.1 - a i ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos h1 hc_neg.le; rwa [div_mul_cancel₀ _ hc_ne] at this
        have hm2 : p.2 - b i ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos h2 hc_neg.le; rwa [div_mul_cancel₀ _ hc_ne] at this
        have hm3 : c * L ≤ (p.1 - a i) + (p.2 - b i) := by
          have := mul_le_mul_of_nonpos_left h3 hc_neg.le
          rw [mul_add, mul_div_cancel₀ _ hc_ne, mul_div_cancel₀ _ hc_ne] at this; exact this
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨div_nonneg_of_nonpos (by linarith) hc_neg.le, div_nonneg_of_nonpos (by linarith) hc_neg.le, ?_⟩
        rw [← add_div, div_le_iff_of_neg hc_neg]; linarith
  refine ⟨⟨L, hL, a, b, d, hd_nz, hd_inj, ?_, ?_⟩⟩
  · calc (⋃ i, obTile a b d i)
        = ⋃ i, Φ ⁻¹' (T i) := by simp_rw [hT_pre]
      _ = Φ ⁻¹' (⋃ i, T i) := (Set.preimage_iUnion).symm
      _ = Φ ⁻¹' S := by rw [hcover]
      _ = obOuter L := hS_pre
  · intro i j hij
    rw [← hT_pre i, ← hT_pre j, ← Φ.preimage_interior, ← Φ.preimage_interior]
    exact (hdisj i j hij).preimage Φ

end OMA.P_oeis_a290653_Bridge


namespace OMA.P_oeis_a290653_Main

open OMA.S_oeis_a290653
open OMA.P_oeis_a290653_Part1
open OMA.P_oeis_a290653_Part3A
open OMA.P_oeis_a290653_Bridge

lemma mkNewF_birth_le (sD : Bool) (e m : Nat) : ∀ p ∈ mkNewF sD e m, p.2 ≤ e := by
  induction m generalizing sD with
  | zero => intro p hp; simp [mkNewF] at hp
  | succ m' ih =>
    intro p hp; simp only [mkNewF, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact le_rfl
    · exact ih (!sD) p hp'

lemma no_perfect_of_checkN {n : ℕ} (hn : 2 ≤ n) (ws : List Wit) (hchk : checkN n ws = true) :
    ¬ HasPerfectDissection n := by
  intro hperf
  obtain ⟨D⟩ := hasPerfectDissection_to_oblique hperf
  obtain ⟨u0, Y, ops, hu0_ge, hu0_le, hraw⟩ := D.exists_validRawSeq hn
  obtain ⟨Y', htr⟩ := validRawSeq_to_validTrace
    (mkNewF_birth_le false 0 (2 * u0 - 1)) (fun _ h => by simp at h) hraw
  exact checkN_sound hchk hu0_ge hu0_le htr

def wit6 : List Wit := [
.d 0 1 1 [-1,1,0],.d 0 3 1 [-1,1,0]]

def wit8 : List Wit := [
.d 0 1 1 [-1,1,1,0],.d 0 3 1 [-1,1,1,0],.d 0 4 1 [-1,0,0,0],
.d 0 6 1 [-1,0,0,0],.d 0 1 1 [-1,1,1,0],.d 0 3 1 [-1,1,1,0]]

def wit9 : List Wit := [
.d 0 1 1 [-1,1,1,0],.d 0 6 1 [-1,0,0,0],.d 0 7 1 [-1,0,0,0],
.d 0 3 1 [-1,1,1,0],.d 0 3 1 [-1,1,1,0],.d 0 3 1 [-1,1,1,0],
.d 3 6 1 [0,0,-1,0],.d 1 4 1 [0,0,-1,0],.d 0 1 1 [-1,1,1,0],
.d 0 1 1 [-1,1,1,0]]

def wit10 : List Wit := [
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 4 1 [-1,1,0,0,0],
.d 1 8 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 8 1 [-1,0,0,0],.d 0 8 1 [-1,0,0,0],.d 0 8 1 [-1,0,0,0],
.d 0 7 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 1 2 [-2,2,3,1,0],.d 0 4 1 [-1,0,0,0,0],.d 0 6 1 [-1,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0],.d 0 6 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 1 6 1 [0,0,0,-1,0],.d 0 6 1 [-1,1,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 9 1 [-1,0,0,0],.d 0 9 1 [-1,0,0,0],
.d 0 9 1 [-1,0,0,0],.d 0 1 1 [-1,1,1,0],.d 1 8 1 [0,-1,0,0],
.d 0 5 2 [-2,1,1,0],.d 0 3 2 [-2,1,1,0],.d 2 7 1 [0,0,-1,0],
.d 0 1 1 [-1,1,1,0],.d 0 3 1 [-1,1,1,0],.d 0 1 2 [-2,1,1,0],
.d 0 1 1 [-1,1,1,0],.d 0 3 1 [-1,1,1,0],.d 3 8 1 [0,-1,0,0],
.d 0 3 1 [-1,1,1,0],.d 4 7 1 [0,0,-1,0]]

def wit11 : List Wit := [
.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 6 1 [-1,1,0,0,0],.d 0 1 1 [-1,1,0,0,0],.d 0 1 1 [-1,1,0,0,0],
.d 1 9 1 [0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0],.d 4 8 1 [0,0,-1,0,0],
.d 0 9 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0],.p 4 3 0 [0,0,-1,1,0],.d 0 8 1 [-1,0,0,0,0],
.d 0 3 2 [-2,2,1,1,0],.p 4 3 0 [0,0,-1,1,0],.d 0 6 1 [-1,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0],.d 0 6 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 7 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 7 1 [-1,0,0,0,0],.p 6 3 0 [0,0,-1,1,0],
.d 0 4 1 [-1,0,0,0,0],.d 0 8 1 [-1,0,0,0,0],.p 7 3 0 [0,0,-1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0],.d 0 9 1 [-1,0,0,0,0],
.d 0 7 1 [-1,0,0,0,0],.d 1 3 2 [0,0,-1,1,0],.d 0 9 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 2 7 1 [0,0,0,-1,0],.d 0 5 1 [-1,1,0,0,0],.d 0 5 1 [-1,1,0,0,0],
.d 0 7 1 [-1,1,0,0,0],.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 1 2 [-2,2,3,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0],.d 6 7 1 [0,0,-1,0,0],.d 0 10 1 [-1,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.p 4 4 0 [0,-1,-2,1,0],
.d 1 4 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 3 6 1 [0,0,-1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 3 6 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 3 6 1 [0,0,0,-1,0],.d 7 10 1 [0,-1,0,0,0],.d 3 4 1 [0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,0],.d 3 4 2 [0,1,-1,-2,0],.d 1 8 1 [0,0,-1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 1 6 1 [0,0,0,-1,0],
.d 8 9 1 [0,-1,0,0,0],.d 1 4 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 5 6 1 [0,0,-1,0],
.d 1 4 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.p 6 4 0 [0,-1,-2,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 3 8 1 [0,0,-1,0]]

def wit12 : List Wit := [
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,1,1,0,0,0],
.d 1 8 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 8 1 [-1,1,0,0,0],.d 0 8 1 [-1,1,0,0,0],.d 0 8 1 [-1,1,0,0,0],
.d 0 7 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,3,1,0],.d 0 4 1 [-1,1,0,0,0,0],.d 1 10 1 [0,-1,0,0,0,0],
.d 0 4 1 [-1,1,0,0,0,0],.d 1 10 1 [0,-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 10 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 10 1 [0,-1,0,0,0],.d 1 10 1 [0,-1,0,0,0],
.d 1 10 1 [0,-1,0,0,0],.d 0 10 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0],.p 4 3 0 [0,0,-1,1,0],.d 0 10 1 [-1,0,0,0,0],
.d 0 3 2 [-2,2,1,1,0],.d 0 10 1 [-1,0,0,0,0],.d 0 10 1 [-1,0,0,0,0],
.d 5 9 1 [0,0,-1,0,0],.d 0 10 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0],
.d 0 1 2 [-2,2,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0],.d 3 8 1 [0,0,-1,0,0],
.p 6 3 0 [0,0,-1,1,0],.d 0 10 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,0],
.d 4 7 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 9 1 [-1,0,0,0,0,0],.p 4 4 0 [0,0,-1,-2,1,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 9 1 [-1,0,0,0,0],.p 4 4 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0],.d 1 10 1 [0,0,-1,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0],.p 4 4 0 [0,0,-1,1,0],.p 6 3 0 [0,0,-1,1,0],
.d 0 8 1 [-1,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0],.d 1 9 1 [0,0,0,-1,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],.p 6 3 0 [0,0,-1,1,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 6 4 0 [0,0,-1,1,0],
.p 7 3 0 [0,0,-1,1,0],.d 0 10 1 [-1,0,0,0,0],.d 0 10 1 [-1,0,0,0,0],
.p 9 3 0 [0,0,-1,1,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0],.p 6 4 0 [0,0,-1,-2,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.p 7 4 0 [0,0,-1,1,0],.d 0 10 1 [-1,0,0,0,0],.d 1 5 2 [0,0,-1,1,0],
.d 0 8 1 [-1,0,0,0,0],.d 0 8 1 [-1,0,0,0,0],.d 0 8 1 [-1,0,0,0,0],
.d 1 5 2 [0,0,-1,1,0],.d 0 4 1 [-1,0,0,0,0],.d 0 8 1 [-1,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0],.d 0 4 1 [-1,0,0,0,0],.d 0 8 1 [-1,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0],.d 0 4 1 [-1,0,0,0,0],.d 0 8 1 [-1,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0],.d 0 8 1 [-1,0,0,0,0],.d 0 10 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,1,1,0,0,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,-1,0],.d 2 6 1 [0,0,0,-1,0],.d 3 6 1 [0,0,0,-1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,3,1,0],.d 1 6 1 [0,0,0,0,-1,0],.d 0 6 1 [-1,1,0,0,0,0],
.d 3 11 1 [0,-1,0,0,0,0],.d 0 6 1 [-1,1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 8 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,1,0,0,0],.d 0 9 1 [-1,1,0,0,0],
.d 0 9 1 [-1,1,0,0,0],.d 0 1 1 [-1,1,1,1,0],.d 2 6 1 [0,0,0,-1,0],
.d 0 5 2 [-2,2,1,1,0],.d 0 3 2 [-2,2,1,1,0],.p 4 3 0 [0,0,-1,1,0],
.d 0 11 1 [-1,0,0,0,0],.d 2 7 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 11 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0],
.d 7 9 1 [0,0,-1,0,0],.d 0 11 1 [-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0],
.p 7 3 0 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 1 8 1 [0,0,-1,0,0],.d 1 8 1 [0,0,-1,0,0],.d 1 8 1 [0,0,-1,0,0],
.p 4 14 1 [-1,-2,-5,5,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 1 10 1 [0,-1,0,0,0],.d 2 7 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 1 10 1 [0,-1,0,0,0],.p 4 5 0 [0,-1,-2,1,0],.p 6 4 0 [0,-1,-2,1,0],
.d 0 9 2 [-2,1,0,1,0],.p 7 3 0 [0,-1,1,0,0],.p 7 16 1 [-1,-4,7,4,0],
.d 0 1 1 [-1,1,1,1,0],.d 1 10 1 [0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,0],
.d 1 10 1 [0,-1,0,0,0],.d 0 7 2 [-2,1,1,0,0],.d 1 6 2 [0,-1,-1,-2,0],
.d 1 10 1 [0,-1,0,0,0],.d 1 10 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 6 2 [-2,1,1,0,0],.d 1 10 1 [0,-1,0,0,0],
.d 0 3 1 [-1,1,1,1,0],.p 4 5 0 [0,-1,-3,1,0],.p 6 4 0 [0,-1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 1 3 2 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 1 3 2 [0,0,-1,1,0],.d 1 10 1 [0,0,-1,0,0],.d 1 10 1 [0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 3 8 1 [0,0,-1,0,0],
.d 8 11 1 [0,-1,0,0,0],.d 3 4 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,0],
.d 5 9 1 [0,0,-1,0,0],.p 6 4 0 [0,-1,-2,1,0],.d 3 8 2 [0,-1,-1,-2,0],
.d 3 6 2 [0,-1,-1,-2,0],.d 1 6 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 2 6 1 [0,0,0,-1,0],.p 4 16 1 [-1,-2,-5,5,0],.d 2 9 1 [0,0,-1,0,0],
.d 0 8 2 [-2,1,0,1,0],.p 4 14 1 [-1,-2,-5,5,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 1 8 1 [0,0,0,-1,0],.d 5 9 1 [0,0,-1,0,0],
.d 2 7 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 2 8 1 [0,0,-1,0,0],.d 1 6 1 [0,0,0,-1,0],.d 3 4 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 1 2 [-2,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 1 4 2 [0,-1,-1,-2,0],.d 2 10 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 4 7 1 [0,0,0,-1,0],.d 2 10 1 [0,-1,0,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 1 9 1 [0,0,-1,0,0],.p 6 4 0 [0,-1,1,0],
.p 7 3 0 [0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 5 2 [-2,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 2 8 1 [0,0,-1,0,0],.d 1 6 1 [0,0,0,-1,0],
.d 3 4 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 3 8 1 [0,0,-1,0,0],
.p 6 14 1 [-1,-2,-5,5,0],.d 6 10 1 [0,-1,0,0,0],.d 3 10 1 [0,-1,0,0,0],
.p 7 16 1 [-1,-2,-5,5,0],.d 0 3 1 [-1,1,1,1,0],.d 4 7 1 [0,0,0,-1,0],
.d 3 10 1 [0,-1,0,0,0],.p 9 3 0 [0,-1,1,0,0],.d 1 7 1 [0,0,-1,0,0],
.p 8 4 0 [0,-1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 1 6 1 [0,0,0,-1,0],
.d 9 11 1 [0,-1,0,0,0],.p 8 4 0 [0,-1,-2,1,0],.d 7 10 1 [0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 3 5 2 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 3 5 2 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.p 9 16 1 [-1,-4,7,4,0],.p 9 3 0 [0,-1,1,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.p 6 5 0 [0,-1,-2,1,0],
.p 7 4 0 [0,-1,-2,1,0],.d 0 3 1 [-1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],
.d 4 6 1 [0,0,0,-1,0],.p 6 14 1 [-1,-2,-5,5,0],.d 3 8 1 [0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,0],.d 4 7 1 [0,0,0,-1,0],.p 8 4 0 [0,-1,1,0],
.p 6 5 0 [0,-1,-3,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 1 4 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0]]

def wit13 : List Wit := [
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,0,0,0],
.d 1 9 1 [0,0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,1,0,0,0,0],.d 4 8 1 [0,0,0,-1,0,0],
.d 0 9 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 4 1 [-1,1,1,0,0,0],.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 8 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 8 1 [-1,1,0,0,0,0],.p 4 3 0 [0,0,0,-1,1,0],.d 0 8 1 [-1,1,0,0,0,0],
.d 0 3 2 [-2,2,2,1,1,0],.p 4 3 0 [0,0,0,-1,1,0],.d 0 6 1 [-1,1,0,0,0,0],
.d 0 1 1 [-1,1,0,0,0,0],.d 1 11 1 [0,-1,0,0,0,0],.d 0 6 1 [-1,1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,0,0,0,0],.d 1 11 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,0,0,0,0],
.d 1 11 1 [0,-1,0,0,0,0],.p 6 3 0 [0,0,0,-1,1,0],.d 0 4 1 [-1,1,0,0,0,0],
.d 0 1 1 [-1,1,0,0,0,0],.d 1 11 1 [0,-1,0,0,0,0],.p 7 3 0 [0,0,0,-1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 11 1 [0,-1,0,0,0,0],.d 1 11 1 [0,-1,0,0,0,0],
.d 0 7 1 [-1,1,0,0,0,0],.d 1 3 2 [0,0,0,-1,1,0],.d 1 11 1 [0,-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 7 1 [0,0,0,0,-1,0],.d 0 5 1 [-1,1,1,0,0,0],.d 0 5 1 [-1,1,1,0,0,0],
.d 0 7 1 [-1,1,1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 2 [-2,2,2,3,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 11 1 [0,-1,0,0,0,0],.d 4 11 1 [0,-1,0,0,0,0],.d 1 11 1 [0,-1,0,0,0,0],
.d 1 11 1 [0,-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0],
.p 4 4 0 [0,0,-1,-2,1,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0],
.p 4 4 0 [0,0,-1,1,0],.d 0 11 1 [-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 7 1 [-1,1,0,0,1,0],.d 0 11 1 [-1,0,0,0,0,0],.d 4 7 1 [0,0,0,-1,0,0],
.d 0 11 1 [-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0],.p 6 3 0 [0,0,-1,1,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 4 8 1 [0,0,0,-1,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 4 2 [0,0,1,-1,-2,0],.d 0 11 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 8 9 1 [0,0,-1,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 5 6 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 6 4 0 [0,0,-1,1,0],
.p 7 3 0 [0,0,-1,1,0],.d 3 6 1 [0,0,0,-1,0],.d 4 6 1 [0,0,0,-1,0],
.d 0 11 1 [-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 6 4 0 [0,0,-1,-2,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 3 8 1 [0,0,0,-1,0],.d 1 5 2 [0,0,-1,1,0],.d 0 11 1 [-1,0,0,0,0],
.d 2 7 2 [0,0,-1,-1,0],.d 0 11 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 3 5 2 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 4 18 1 [-1,2,-3,-7,7,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 1 8 1 [0,0,0,-1,0,0],.p 4 20 1 [-1,2,-3,-7,7,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.p 4 5 0 [0,0,-1,-2,1,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 4 5 0 [0,0,-1,-2,1,0],.p 6 4 0 [0,0,-1,-2,1,0],
.d 0 9 2 [-2,2,1,0,1,0],.p 7 3 0 [0,0,-1,1,0,0],.p 7 20 1 [-1,2,-5,9,5,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 6 17 1 [-1,2,-4,8,4,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 1 3 2 [0,0,-1,1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 2 11 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 6 2 [-2,2,1,1,0,0],.d 2 11 1 [0,0,-1,0,0,0],
.d 0 10 1 [-1,0,0,0,0],.d 0 10 1 [-1,0,0,0,0],.d 0 10 1 [-1,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 4 5 0 [0,0,-1,-3,1,0],.p 6 4 0 [0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 1 3 2 [0,0,-1,1,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0,0],
.p 4 5 0 [0,0,-1,-3,1,0],.p 7 3 0 [0,0,-1,1,0,0],.p 7 18 1 [-1,2,-5,9,5,0],
.p 6 19 1 [-1,2,-4,8,4,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 2 10 1 [0,0,0,-1,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 1 10 1 [0,0,0,-1,0,0],.d 0 6 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 7 1 [-1,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.p 6 4 0 [0,0,-1,-2,1,0],
.p 7 3 0 [0,0,-1,1,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0,0],.p 4 19 1 [-1,2,-2,-6,6,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 2 9 1 [0,0,0,-1,0,0],.p 4 17 1 [-1,2,-2,-6,6,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 6 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 7 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 7 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 7 1 [-1,0,0,0,0,0],.d 1 9 1 [0,0,0,-1,0,0],.p 6 4 0 [0,0,-1,1,0],
.p 7 3 0 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 6 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 7 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 7 1 [-1,0,0,0,0,0],
.p 6 17 1 [-1,2,-2,-6,6,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.p 7 19 1 [-1,2,-2,-6,6,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.p 9 3 0 [0,0,-1,1,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.p 8 4 0 [0,0,-1,1,0],.d 0 9 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 8 19 1 [-1,2,-4,8,4,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 8 18 1 [-1,2,-5,9,5,0],.p 8 3 0 [0,0,-1,1,0,0],
.p 6 5 0 [0,0,-1,-3,1,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.p 10 3 0 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.p 8 4 0 [0,0,-1,-2,1,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 7 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],.p 9 17 1 [-1,2,-4,8,4,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 9 20 1 [-1,2,-5,9,5,0],.p 9 3 0 [0,0,-1,1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 6 5 0 [0,0,-1,-2,1,0],
.p 7 4 0 [0,0,-1,-2,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.p 6 20 1 [-1,2,-3,-7,7,0],.p 7 5 0 [0,0,-1,-2,1,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.p 7 18 1 [-1,2,-3,-7,7,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.p 8 4 0 [0,0,-1,1,0],.p 6 5 0 [0,0,-1,-3,1,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 1 7 1 [0,0,0,-1,0,0],.d 0 10 1 [-1,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0],.d 0 10 1 [-1,0,0,0,0],.d 0 10 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 2 [-2,2,2,3,1,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 1 3 2 [0,0,-1,0,1,0],.d 0 9 1 [-1,0,0,0,0,0],.d 1 11 1 [0,0,-1,0,0,0],
.d 0 1 2 [-2,2,3,2,1,0],.d 1 11 1 [0,0,-1,0,0,0],.p 6 3 0 [0,0,-1,1,0],
.d 0 7 1 [-1,0,0,0,0,0],.d 1 9 1 [0,0,0,-1,0,0],.d 0 6 1 [-1,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0],.d 1 3 2 [0,0,0,-1,1,0],
.d 0 6 1 [-1,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.p 6 3 0 [0,0,-1,1,0],.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0],.d 0 10 1 [-1,0,0,0,0],.p 9 3 0 [0,0,-1,1,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0],.p 8 3 0 [0,0,-1,1,0],
.d 0 11 1 [-1,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 6 1 [-1,1,1,0,0,0],
.d 0 1 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,0,0,0],.d 2 8 1 [0,0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 4 8 1 [0,0,0,-1,0,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,1,1,0,0,0],
.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],
.p 4 3 0 [0,0,0,-1,1,0],.d 1 3 2 [0,0,0,-1,1,0],.d 0 3 2 [-2,2,2,1,1,0],
.p 4 3 0 [0,0,0,-1,1,0],.d 1 8 1 [0,0,0,0,-1,0],.d 0 5 1 [-1,1,0,0,0,0],
.d 0 8 1 [-1,1,0,0,0,0],.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 5 1 [-1,1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 5 1 [-1,1,0,0,0,0],
.d 0 7 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 5 1 [-1,1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 5 1 [-1,1,0,0,0,0],.d 0 7 1 [-1,1,0,0,0,0],
.p 6 3 0 [0,0,0,-1,1,0],.d 3 12 1 [0,-1,0,0,0,0],.d 0 5 1 [-1,1,0,0,0,0],
.d 0 8 1 [-1,1,0,0,0,0],.p 7 3 0 [0,0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 9 1 [-1,1,0,0,0,0],.d 0 9 1 [-1,1,0,0,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 1 3 2 [0,0,0,-1,1,0],.d 0 9 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 2 7 1 [0,0,0,0,-1,0],
.d 0 5 1 [-1,1,1,0,0,0],.d 0 5 1 [-1,1,1,0,0,0],.d 0 7 1 [-1,1,1,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,3,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,1,0,0,0,0],
.d 6 7 1 [0,0,0,-1,0,0],.d 0 10 1 [-1,1,0,0,0,0],.d 0 10 1 [-1,1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 4 4 0 [0,0,-1,-2,1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 4 2 [0,0,1,-1,-2,0],
.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,-1,0],.d 2 6 1 [0,0,0,-1,0],.p 4 4 0 [0,0,-1,1,0],
.p 6 3 0 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 7 10 1 [0,0,-1,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 1 8 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 6 7 1 [0,0,0,-1,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],.p 9 3 0 [0,0,-1,1,0],
.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],.d 6 9 1 [0,0,0,-1,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],
.p 6 4 0 [0,0,-1,-2,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 7 4 0 [0,0,-1,1,0],.d 0 12 1 [-1,0,0,0,0],
.d 1 3 2 [0,0,-1,1,0],.d 1 3 2 [0,0,-1,1,0],.d 1 5 2 [0,0,-1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 4 17 1 [-1,-2,-5,-8,5,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 3 [-3,4,5,2,1,0],
.d 1 6 1 [0,0,0,-1,0],.d 2 6 1 [0,0,0,-1,0],.p 4 19 1 [-1,-2,-5,5,0],
.p 6 19 1 [-1,-3,-7,6,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 4 6 0 [0,-1,-2,-4,1,0],.p 6 5 0 [0,-1,-2,1,0],
.d 1 11 1 [0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 4 6 0 [0,-1,-2,-4,1,0],.p 7 4 0 [0,-1,-2,1,0,0],.p 7 19 1 [-1,-4,-9,7,4,0],
.p 6 18 1 [-1,-3,-7,6,3,0],.d 1 11 1 [0,-1,0,0,0,0],.d 1 8 1 [0,0,0,-1,0],
.d 2 7 1 [0,0,0,-1,0],.p 8 19 1 [-1,-5,8,4,0],.p 8 19 1 [-1,-5,8,4,0],
.p 8 3 0 [0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 4 [-4,5,3,6,2,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 1 11 1 [0,-1,0,0,0,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 11 1 [0,-1,0,0,0],.d 4 10 1 [0,0,-1,0,0],.d 1 11 1 [0,-1,0,0,0],
.d 1 5 2 [0,-1,1,0,0],.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 5 2 [0,-1,1,0,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 1 11 1 [0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,0],
.d 1 3 2 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 6 10 1 [0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 2 6 1 [0,0,0,-1,0],.p 4 7 0 [0,-2,-1,2,0],.p 6 5 0 [0,-1,-3,1,0],
.d 3 8 1 [0,0,-1,0,0],.p 7 4 0 [0,-1,1,0,0],.p 7 20 1 [-1,-4,7,4,0],
.d 3 8 1 [0,0,0,-1,0],.p 4 7 0 [0,-2,1,2,0],.d 0 5 2 [-2,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.p 6 3 0 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 5 2 [-2,1,1,1,0],.d 1 5 2 [0,0,-1,1,0],
.d 2 11 1 [0,0,-1,0,0],.d 2 11 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 11 1 [0,0,-1,0,0,0],.d 1 9 1 [0,-1,-1,0,-1,0],.d 0 6 3 [-3,1,2,2,1,0],
.d 0 4 3 [-3,1,2,2,1,0],.p 6 3 0 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 7 9 1 [0,0,-1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,-1,0],.p 8 3 0 [0,0,-1,1,0],.p 6 21 1 [-1,-4,-8,7,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 4 6 1 [0,0,0,-1,0],
.p 9 3 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.p 6 5 0 [0,-1,-2,1,0],
.p 7 4 0 [0,-1,-2,1,0,0],.d 2 6 2 [0,-1,0,1,0],.p 9 3 0 [0,-1,1,0,0],
.p 9 21 1 [-1,-6,9,5,0],.d 6 7 1 [0,0,0,-1,0,0],.d 4 7 1 [0,0,0,-1,0,0],
.d 2 12 1 [0,-1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],.d 5 11 1 [0,0,-1,0,0],
.d 2 12 1 [0,-1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],.d 1 3 2 [0,0,-1,1,0],
.d 6 9 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 4 20 1 [-1,-2,-5,-11,5,0],.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],
.p 4 21 1 [-1,-2,-5,5,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 3 [-3,4,5,2,1,0],.d 1 6 1 [0,0,0,-1,0],.d 2 6 1 [0,0,0,-1,0],
.p 4 19 1 [-1,-2,-5,5,0],.p 6 19 1 [-1,-3,-7,6,0],.d 0 1 1 [-1,1,1,1,0],
.d 2 9 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 3 [-3,2,1,2,4,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.p 6 20 1 [-1,-3,-7,6,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,-1,0],.d 7 10 1 [0,0,-1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 1 8 1 [0,0,0,-1,0],
.d 2 7 1 [0,0,0,-1,0],.d 4 6 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 9 12 1 [0,-1,0,0,0,0],.d 6 7 1 [0,0,0,-1,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 5 6 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 2 6 1 [0,0,0,-1,0],.d 3 6 1 [0,0,0,-1,0],.d 4 6 1 [0,0,0,-1,0],
.d 4 10 1 [0,0,-1,0,0],.d 6 7 2 [0,1,-1,-2,0,0],.d 4 7 2 [0,1,-1,-2,0,0],
.d 3 9 1 [0,0,-1,-1,-1,0],.d 2 4 2 [0,-1,1,0,0],.d 3 10 1 [0,0,-1,0,0,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 1 2 [-2,1,1,1,0],.d 1 6 1 [0,0,0,-1,0],
.p 6 3 0 [0,-1,0,1,0],.d 2 7 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 1 3 2 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 1 10 1 [0,0,-1,0,0],
.d 1 10 1 [0,0,-1,0,0],.d 1 8 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,0],
.d 4 10 1 [0,0,-1,0,0],.d 2 9 1 [0,0,-1,0,0],.d 8 9 1 [0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 4 9 1 [0,0,-1,0,0],.d 3 9 1 [0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 5 9 1 [0,0,-1,0,0],.p 6 5 0 [0,-1,-3,1,0],
.p 7 4 0 [0,-1,1,0,0],.p 9 3 0 [0,-1,1,0,0],.p 8 20 1 [-1,-5,8,4,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 0 1 3 [-3,2,4,1,2,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,-1,0],.d 2 6 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,0],
.d 4 7 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 4 8 1 [0,0,0,-1,0,0],.d 10 11 1 [0,-1,0,0,0,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 1 8 1 [0,0,0,-1,0],.d 2 7 1 [0,0,0,-1,0],.d 4 6 1 [0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 8 9 1 [0,0,-1,0,0,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 5 6 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 6 19 1 [-1,-2,-5,5,0],.p 7 19 1 [-1,-3,-7,6,0],.d 3 6 1 [0,0,0,-1,0],
.d 4 6 1 [0,0,0,-1,0],.p 9 20 1 [-1,-3,-7,6,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 11 1 [0,-1,0,0,0],
.p 6 20 1 [-1,-2,-5,-11,5,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 7 21 1 [-1,-2,-5,5,0],.d 3 8 1 [0,0,0,-1,0],
.p 10 20 1 [-1,-5,8,4,0],.d 1 8 1 [0,0,-1,0,0],.d 1 8 1 [0,0,-1,0,0],
.p 10 3 0 [0,-1,1,0,0],.p 9 4 0 [0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,0],
.p 10 3 0 [0,-1,1,0,0],.d 2 9 1 [0,0,-1,0,0],.p 8 5 0 [0,-1,-3,1,0],
.d 6 9 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,0],.d 3 5 2 [0,0,-1,1,0],
.d 7 9 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,0],.d 6 10 1 [0,0,-1,0,0],
.d 8 9 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,0],.d 5 6 1 [0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,0],.d 4 6 1 [0,0,0,-1,0],.d 5 8 1 [0,0,0,-1,0],
.p 11 21 1 [-1,-6,9,5,0],.p 11 3 0 [0,-1,1,0,0],.d 2 7 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 1 2 [-2,1,1,1,0],
.p 9 4 0 [0,-1,-2,1,0,0],.d 1 7 1 [0,0,0,-1,0,0],.p 8 5 0 [0,-1,-2,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 6 3 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 3 7 2 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 8 11 1 [0,0,-1,0,0,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 8 21 1 [-1,-4,-8,7,0],.p 6 3 0 [0,0,-1,1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 8 3 0 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,0],
.p 9 3 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 6 11 1 [0,0,-1,0,0],
.d 3 5 2 [0,0,-1,1,0],.p 10 3 0 [0,-1,1,0,0],.p 10 19 1 [-1,-5,8,4,0],
.p 10 19 1 [-1,-5,8,4,0],.d 4 6 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,0],
.p 8 18 1 [-1,-3,-7,6,3,0],.d 0 3 1 [-1,1,1,1,1,0],.p 8 19 1 [-1,-4,-9,7,4,0],
.p 8 4 0 [0,-1,-2,1,0,0],.p 6 6 0 [0,-1,-2,-4,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 5 6 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 6 19 1 [-1,-2,-5,5,0],
.p 7 19 1 [-1,-3,-7,6,0],.d 3 6 1 [0,0,0,-1,0],.d 4 6 1 [0,0,0,-1,0],
.p 8 5 0 [0,-1,-2,1,0],.d 4 9 1 [0,0,0,-1,0],.p 6 6 0 [0,-1,-2,-4,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 6 17 1 [-1,-2,-5,-8,5,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 3 8 1 [0,0,0,-1,0],.p 9 20 1 [-1,-4,7,4,0],.p 9 4 0 [0,-1,1,0,0],
.p 6 7 0 [0,-1,-3,1,0],.d 3 6 1 [0,0,0,-1,0],.p 6 7 0 [0,-1,-4,1,0],
.p 7 5 0 [0,-1,-3,1,0],.d 0 3 1 [-1,1,1,1,0],.d 4 7 1 [0,0,0,-1,0],
.d 3 5 2 [0,0,-1,1,0],.d 3 8 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 8 9 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 1 8 1 [0,0,-1,0,0],.d 1 8 1 [0,0,-1,0,0],.d 1 8 1 [0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.p 6 4 0 [0,-1,-2,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 1 11 1 [0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,0],
.d 1 11 1 [0,-1,0,0,0],.d 1 5 2 [0,-1,0,1,0],.d 4 8 2 [0,-1,1,0,0],
.d 1 3 2 [0,-1,0,1,0],.d 1 11 1 [0,-1,0,0,0],.d 1 11 1 [0,-1,0,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 2 10 1 [0,0,-1,0,0],.d 1 10 1 [0,0,-1,0,0],
.d 1 10 1 [0,0,-1,0,0],.d 1 10 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 3 5 2 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 4 6 2 [0,-1,1,0,0],.d 2 7 2 [0,-1,0,-1,0],.d 5 10 2 [0,-1,-1,0,0],
.d 4 6 2 [0,-1,1,0,0],.d 2 11 1 [0,-1,0,0,0],.d 4 8 2 [0,-1,1,0,0],
.d 2 11 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,0],.d 1 8 1 [0,0,-1,0,0],
.d 1 3 2 [0,0,-1,1,0],.d 1 5 2 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],.d 3 8 1 [0,0,-1,0,0],
.d 1 4 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.p 6 4 0 [0,-1,-2,1,0],.d 6 8 2 [0,-1,1,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 3 11 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 3 11 1 [0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],
.p 8 4 0 [0,-1,-2,1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 4 10 1 [0,0,-1,0,0],.d 3 10 1 [0,0,-1,0,0],.d 1 4 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 3 8 1 [0,0,-1,0,0],.d 1 4 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.p 8 4 0 [0,-1,-2,1,0],.d 0 1 1 [-1,1,1,1,0]]

def wit14 : List Wit := [
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,1,1,1,0,0,0],
.d 1 8 1 [0,0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 8 1 [-1,1,1,0,0,0],.d 0 8 1 [-1,1,1,0,0,0],.d 0 8 1 [-1,1,1,0,0,0],
.d 0 7 1 [-1,1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,2,3,1,0],.d 0 4 1 [-1,1,1,0,0,0,0],.d 1 10 1 [0,0,-1,0,0,0,0],
.d 0 4 1 [-1,1,1,0,0,0,0],.d 1 10 1 [0,0,-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 1 10 1 [0,0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,0,-1,0],.d 0 6 1 [-1,1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 10 1 [0,0,-1,0,0,0],.d 1 10 1 [0,0,-1,0,0,0],
.d 1 10 1 [0,0,-1,0,0,0],.d 0 10 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,1,0,0,0,0],.p 4 3 0 [0,0,0,-1,1,0],.d 0 10 1 [-1,1,0,0,0,0],
.d 0 3 2 [-2,2,2,1,1,0],.d 0 10 1 [-1,1,0,0,0,0],.d 0 10 1 [-1,1,0,0,0,0],
.d 5 9 1 [0,0,0,-1,0,0],.d 0 10 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,1,0,0,0,0],
.d 0 1 2 [-2,2,2,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,1,0,0,0,0],.d 3 8 1 [0,0,0,-1,0,0],
.p 6 3 0 [0,0,0,-1,1,0],.d 0 10 1 [-1,1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 4 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 6 1 [-1,1,1,0,0,0],.d 0 7 1 [-1,1,1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 9 1 [-1,1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 9 1 [-1,1,0,0,0,0,0],.p 4 4 0 [0,0,0,-1,-2,1,0],
.d 0 9 1 [-1,1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 9 1 [-1,1,0,0,0,0],.p 4 4 0 [0,0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 8 1 [-1,1,0,0,0,0,0],
.d 1 10 1 [0,0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 8 1 [-1,1,0,0,0,0],.d 0 8 1 [-1,1,0,0,0,0],.p 4 4 0 [0,0,0,-1,1,0],
.p 6 3 0 [0,0,0,-1,1,0],.d 0 8 1 [-1,1,0,0,0,0],.d 0 7 1 [-1,1,0,0,0,0,0],
.d 1 9 1 [0,0,0,0,-1,0,0],.d 0 1 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,0,0,0,0],
.d 0 4 1 [-1,1,0,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0,0],.d 0 1 1 [-1,1,0,0,0,0],
.d 0 1 1 [-1,1,0,0,0,0],.p 6 3 0 [0,0,0,-1,1,0],.d 1 12 1 [0,-1,0,0,0,0,0],
.d 0 7 1 [-1,1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,1,0,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0,0],
.d 0 4 1 [-1,1,0,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 1 12 1 [0,-1,0,0,0,0,0],.d 0 6 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,1,0,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0,0],
.d 0 4 1 [-1,1,0,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 1 12 1 [0,-1,0,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.p 6 4 0 [0,0,0,-1,1,0],.p 7 3 0 [0,0,0,-1,1,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.p 9 3 0 [0,0,0,-1,1,0],
.d 0 1 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,0,0,0,0],.d 0 4 1 [-1,1,0,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0,0],.d 0 1 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.p 6 4 0 [0,0,0,-1,-2,1,0],
.d 1 12 1 [0,-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0,0],
.p 7 4 0 [0,0,0,-1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.d 1 5 2 [0,0,0,-1,1,0],
.d 0 8 1 [-1,1,0,0,0,0],.d 0 8 1 [-1,1,0,0,0,0],.d 0 8 1 [-1,1,0,0,0,0],
.d 1 5 2 [0,0,0,-1,1,0],.d 0 4 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 0 6 1 [-1,1,0,0,0,0],.d 0 4 1 [-1,1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.d 0 4 1 [-1,1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,1,1,1,0,0,0],.d 3 4 1 [0,0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 2 6 1 [0,0,0,0,-1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 1 4 1 [0,0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 2 [-2,2,2,2,3,1,0],
.d 1 6 1 [0,0,0,0,0,-1,0],.d 0 6 1 [-1,1,1,0,0,0,0],.d 4 12 1 [0,-1,0,0,0,0,0],
.d 0 6 1 [-1,1,1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 8 1 [-1,1,1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,0,-1,0],
.d 0 6 1 [-1,1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 9 1 [-1,1,1,0,0,0],.d 0 9 1 [-1,1,1,0,0,0],.d 0 9 1 [-1,1,1,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],.d 0 5 2 [-2,2,2,1,1,0],
.d 0 3 2 [-2,2,2,1,1,0],.p 4 3 0 [0,0,0,-1,1,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.d 4 12 1 [0,-1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.p 7 3 0 [0,0,0,-1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 4 21 1 [-1,2,-3,-8,8,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 1 8 1 [0,0,0,-1,0,0],.p 4 23 1 [-1,2,-3,-8,8,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],
.p 4 5 0 [0,0,-1,-2,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 4 5 0 [0,0,-1,-2,1,0],.p 6 4 0 [0,0,-1,-2,1,0],
.d 0 9 2 [-2,2,1,0,1,0],.p 7 3 0 [0,0,-1,1,0,0],.p 7 25 1 [-1,2,-6,11,6,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 6 22 1 [-1,2,-5,10,5,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 1 3 2 [0,0,-1,1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 1 10 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 6 2 [-2,2,1,1,0,0],.d 1 10 1 [0,0,-1,0,0,0],
.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 4 5 0 [0,0,-1,-3,1,0],.p 6 4 0 [0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 9 1 [-1,1,0,0,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 1 10 1 [0,0,0,-1,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 4 10 1 [0,0,0,-1,0,0],
.d 0 1 1 [-1,1,0,0,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 4 9 1 [0,0,0,-1,0,0],.d 0 1 1 [-1,1,0,0,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 3 8 1 [0,0,0,-1,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 5 9 1 [0,0,0,-1,0,0],.p 6 4 0 [0,0,-1,-2,1,0],.p 7 3 0 [0,0,-1,1,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 4 6 2 [0,0,-1,1,0,0],.d 2 11 1 [0,0,-1,0,0,0],
.d 3 6 2 [0,0,-1,-1,-2,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 4 26 1 [-1,2,-3,-8,8,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 8 2 [-2,2,1,0,1,0],.p 4 23 1 [-1,2,-3,-8,8,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 5 9 1 [0,0,0,-1,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 2 8 1 [0,0,0,-1,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 1 2 [-2,2,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 2 10 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 4 7 1 [0,0,0,0,-1,0],.d 2 10 1 [0,0,-1,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 1 9 1 [0,0,0,-1,0,0],.d 0 12 1 [-1,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],.p 6 4 0 [0,0,-1,1,0],
.p 7 3 0 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 2 8 1 [0,0,0,-1,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 3 8 1 [0,0,0,-1,0,0],.p 6 22 1 [-1,2,-3,-8,8,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 3 10 1 [0,0,-1,0,0,0],.p 7 25 1 [-1,2,-3,-8,8,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 4 7 1 [0,0,0,0,-1,0],.d 3 10 1 [0,0,-1,0,0,0],
.p 9 3 0 [0,0,-1,1,0,0],.d 1 7 1 [0,0,0,-1,0,0],.p 8 4 0 [0,0,-1,1,0],
.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 8 23 1 [-1,2,-5,10,5,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 8 24 1 [-1,2,-7,12,7,0],.p 8 3 0 [0,0,-1,1,0,0],.p 6 5 0 [0,0,-1,-3,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 9 11 1 [0,0,-1,0,0,0],.p 8 4 0 [0,0,-1,-2,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 5 2 [0,0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 3 5 2 [0,0,0,-1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 9 27 1 [-1,2,-7,12,7,0],
.p 9 3 0 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 6 5 0 [0,0,-1,-2,1,0],.p 7 4 0 [0,0,-1,-2,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,-1,0],.d 4 6 1 [0,0,0,0,-1,0],.p 6 25 1 [-1,2,-4,-9,9,0],
.d 3 8 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 4 7 1 [0,0,0,0,-1,0],
.p 8 4 0 [0,0,-1,1,0],.p 6 5 0 [0,0,-1,-3,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 1 7 1 [0,0,0,-1,0,0],.d 0 12 1 [-1,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 1 9 1 [0,0,0,-1,0,0],
.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 4 9 1 [0,0,0,-1,0,0],.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],
.d 4 6 2 [0,0,-1,1,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 1 3 2 [0,0,0,-1,1,0],
.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0],.p 6 3 0 [0,0,-1,1,0],
.d 0 12 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 8 3 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 11 1 [-1,0,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0,0],.p 4 24 1 [-1,2,-3,-7,-11,7,0],
.d 0 11 1 [-1,0,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0],.p 4 25 1 [-1,2,-3,-7,7,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0,0],
.d 0 10 3 [-3,3,2,1,1,2,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 3 [-3,3,4,5,2,1,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.p 4 27 1 [-1,2,-3,-7,7,0],
.p 6 25 1 [-1,2,-4,-9,8,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0,0],
.d 0 7 1 [-1,1,1,0,0,1,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0,0,0],.p 4 6 0 [0,0,-1,-2,-4,1,0],.p 6 5 0 [0,0,-1,-2,1,0],
.d 0 11 1 [-1,0,0,0,0,0],.p 6 27 2 [-2,4,-3,-8,11,0],.d 3 4 1 [0,0,0,0,0,-1,0],
.d 0 11 1 [-1,0,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0,0],.p 4 6 0 [0,0,-1,-2,-4,1,0],
.p 7 4 0 [0,0,-1,-2,1,0,0],.p 7 24 1 [-1,2,-5,-11,9,5,0],.p 6 24 1 [-1,2,-4,-9,8,4,0],
.d 3 6 1 [0,0,0,0,0,-1,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.p 8 23 1 [-1,2,-6,10,5,0],.p 8 23 1 [-1,2,-6,10,5,0],.p 8 3 0 [0,0,-1,1,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 4 [-4,4,5,3,6,2,0],
.d 0 11 1 [-1,0,0,0,0,0,0],.d 8 9 1 [0,0,0,-1,0,0,0],.d 0 11 1 [-1,0,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 2 12 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],.d 2 12 1 [0,0,-1,0,0,0],
.d 2 12 1 [0,0,-1,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 1 5 2 [0,0,-1,1,0,0],.d 1 4 1 [0,0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 12 1 [0,0,-1,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 9 1 [0,0,0,-1,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.p 4 7 0 [0,0,-1,-4,1,0],.d 2 9 1 [0,0,0,-1,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.p 4 6 0 [0,0,-1,-3,1,0],
.d 3 9 1 [0,0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,0,0,0],
.p 4 7 0 [0,0,-2,-1,2,0],.p 6 5 0 [0,0,-1,-3,1,0],.d 3 8 1 [0,0,0,-1,0,0],
.p 7 4 0 [0,0,-1,1,0,0],.p 7 25 1 [-1,2,-5,9,5,0],.p 6 25 1 [-1,2,-4,8,4,0],
.d 0 11 1 [-1,0,0,0,0,0],.p 4 7 0 [0,0,-2,1,2,0],.p 7 13 1 [-1,2,-2,6,2,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,1,1,1,0,0,0],
.d 1 10 1 [0,-1,-1,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,2,3,1,0],.d 0 10 1 [-1,0,0,0,0,0,0],.d 1 12 1 [0,0,-1,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0,0],.d 1 12 1 [0,0,-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 1 12 1 [0,0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,0,-1,0],.d 0 6 1 [-1,1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 12 1 [0,0,-1,0,0,0],.d 1 12 1 [0,0,-1,0,0,0],
.d 1 12 1 [0,0,-1,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 4 26 2 [-2,4,-1,-9,9,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 1 8 1 [0,0,0,-1,0,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.p 4 7 0 [0,0,-1,-3,1,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 4 6 0 [0,0,-1,-3,1,0],.p 6 5 0 [0,0,-1,-3,1,0],
.d 2 8 1 [0,0,0,-1,0,0],.p 7 4 0 [0,0,-1,1,0,0],.p 7 27 1 [-1,2,-5,9,5,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 6 23 1 [-1,2,-4,8,4,0],.p 8 3 0 [0,0,-1,1,0,0],
.p 8 26 1 [-1,2,-6,10,5,0],.p 8 26 2 [-2,4,-5,13,5,0],.p 8 21 1 [-1,2,-6,10,5,0],
.p 8 3 0 [0,0,-1,1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 4 7 1 [0,0,0,0,-1,0],.p 7 13 1 [-1,2,-2,6,2,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0,0],.d 1 7 1 [0,0,0,0,-1,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.p 6 3 0 [0,0,0,-1,1,0],.p 4 13 1 [-1,2,0,-4,4,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 6 3 0 [0,0,-1,0,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 2 11 1 [0,0,0,-1,0,0],.d 0 9 1 [-1,0,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 9 1 [-1,0,0,0,0,0,0],.d 1 11 1 [0,0,0,-1,0,0,0],.d 0 9 1 [-1,0,0,0,0,0,0],
.d 1 3 3 [0,0,-1,-2,1,2,0],.d 0 1 2 [-2,2,2,3,2,1,0],.d 0 4 3 [-3,3,1,2,2,1,0],
.p 6 3 0 [0,0,0,-1,1,0],.p 4 13 1 [-1,2,0,-4,4,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0,0],
.d 1 9 1 [0,0,0,0,-1,0,0],.d 0 6 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 7 1 [-1,0,0,0,0,0,0],.d 3 4 1 [0,0,0,0,0,-1,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0,0],.p 6 24 1 [-1,2,-5,-10,9,0],.d 0 9 1 [-1,0,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0,0],
.p 8 3 0 [0,0,0,-1,1,0],.p 6 27 1 [-1,2,-5,-10,9,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 7 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 6 1 [-1,0,0,0,0,0],.p 6 5 0 [0,0,-1,-2,1,0],.p 9 3 0 [0,0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0,0],.p 6 5 0 [0,0,-1,-2,1,0],.p 7 4 0 [0,0,-1,-2,1,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.p 9 3 0 [0,0,-1,1,0,0],.p 9 25 1 [-1,2,-7,11,6,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 8 3 0 [0,0,-1,1,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.p 8 22 1 [-1,2,-6,10,5,0],.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 11 1 [-1,0,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 1 11 1 [0,0,0,-1,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.p 7 4 0 [0,0,-1,1,0,0],.d 0 9 1 [-1,0,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0,0,0],
.p 4 24 1 [-1,2,-2,-6,-13,6,0],.d 0 9 1 [-1,0,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 9 1 [-1,0,0,0,0,0],
.p 4 25 1 [-1,2,-2,-6,6,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0,0,0],.d 1 3 3 [0,0,-1,-2,1,2,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 1 3 [-3,3,4,5,2,1,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.p 4 23 1 [-1,2,-2,-6,6,0],.p 6 22 1 [-1,2,-3,-8,7,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0,0],.d 0 3 3 [-3,3,2,1,2,4,0],
.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],.p 6 23 1 [-1,2,-3,-8,7,0],
.d 0 9 1 [-1,0,0,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],.d 7 12 1 [0,0,-1,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],
.p 6 3 0 [0,0,-1,0,1,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 1 10 1 [0,0,0,-1,0,0],.d 0 6 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.p 6 5 0 [0,0,-1,-3,1,0],
.p 7 4 0 [0,0,-1,1,0,0],.p 9 3 0 [0,0,-1,1,0,0],.p 8 25 1 [-1,2,-6,10,5,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0,0],
.d 0 1 3 [-3,3,2,4,1,2,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 7 1 [-1,0,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.p 6 23 1 [-1,2,-2,-6,6,0],.p 7 22 1 [-1,2,-3,-8,7,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 9 23 1 [-1,2,-3,-8,7,0],.d 0 4 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],
.p 6 24 1 [-1,2,-2,-6,-13,6,0],.d 0 10 1 [-1,0,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0,0],.p 7 25 1 [-1,2,-2,-6,6,0],.d 0 10 1 [-1,0,0,0,0,0],
.p 10 25 1 [-1,2,-6,10,5,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.p 10 3 0 [0,0,-1,1,0,0],.p 9 4 0 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 10 3 0 [0,0,-1,1,0,0],.d 0 8 1 [-1,0,0,0,0,0],.p 8 5 0 [0,0,-1,-3,1,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,0,-1,0],
.d 0 6 1 [-1,1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 8 23 1 [-1,2,-4,8,4,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 9 3 0 [0,0,-1,1,0,0],.p 9 26 2 [-2,4,-5,13,5,0],.p 9 21 1 [-1,2,-6,10,5,0],
.p 9 3 0 [0,0,-1,1,0,0],.p 9 26 1 [-1,2,-6,10,5,0],.d 0 12 1 [-1,0,0,0,0,0],
.p 8 27 1 [-1,2,-5,9,5,0],.p 8 4 0 [0,0,-1,1,0,0],.p 6 6 0 [0,0,-1,-3,1,0],
.p 7 5 0 [0,0,-1,-3,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 6 7 0 [0,0,-2,1,2,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 7 26 2 [-2,4,-1,-9,9,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.p 9 13 1 [-1,2,-2,6,2,0],
.p 11 22 1 [-1,2,-6,10,5,0],.p 11 3 0 [0,0,-1,1,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0],.p 11 3 0 [0,0,-1,1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 11 25 1 [-1,2,-7,11,6,0],.p 11 3 0 [0,0,-1,1,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 7 1 [-1,0,0,0,0,0],.p 9 4 0 [0,0,-1,-2,1,0,0],.d 3 4 1 [0,0,0,0,0,-1,0],
.p 8 5 0 [0,0,-1,-2,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],.p 6 3 0 [0,0,0,-1,1,0],
.d 0 9 1 [-1,0,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0,0,0],.p 8 27 1 [-1,2,-5,-10,9,0],.p 6 3 0 [0,0,0,-1,1,0],
.p 9 5 0 [0,0,-1,-2,1,0],.d 0 10 1 [-1,0,0,0,0,0],.p 9 24 1 [-1,2,-5,-10,9,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 4 1 [-1,0,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 11 1 [-1,0,0,0,0,0,0],.p 8 13 1 [-1,2,0,-4,4,0],.p 8 3 0 [0,0,0,-1,1,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],.p 9 13 1 [-1,2,0,-4,4,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 9 3 0 [0,0,0,-1,1,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.p 10 4 0 [0,0,-1,1,0,0],.d 3 4 1 [0,0,0,0,-1,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 10 3 0 [0,0,-1,1,0,0],
.p 10 23 1 [-1,2,-6,10,5,0],.p 10 23 1 [-1,2,-6,10,5,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 8 24 1 [-1,2,-4,-9,8,4,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.p 8 24 1 [-1,2,-5,-11,9,5,0],.p 8 4 0 [0,0,-1,-2,1,0,0],.p 6 6 0 [0,0,-1,-2,-4,1,0],
.d 0 12 1 [-1,0,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.p 6 27 1 [-1,2,-3,-7,7,0],.p 7 25 1 [-1,2,-4,-9,8,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 9 27 2 [-2,4,-3,-8,11,0],.p 8 5 0 [0,0,-1,-2,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 6 6 0 [0,0,-1,-2,-4,1,0],.d 0 12 1 [-1,0,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 6 24 1 [-1,2,-3,-7,-11,7,0],.d 0 12 1 [-1,0,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0,0],.p 7 25 1 [-1,2,-3,-7,7,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 10 13 1 [-1,2,-2,6,2,0],.p 9 25 1 [-1,2,-4,8,4,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 9 25 1 [-1,2,-5,9,5,0],.p 9 4 0 [0,0,-1,1,0,0],
.p 6 7 0 [0,0,-1,-3,1,0],.d 0 12 1 [-1,0,0,0,0,0],.p 6 7 0 [0,0,-1,-4,1,0],
.p 7 5 0 [0,0,-1,-3,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.p 7 6 0 [0,0,-1,-3,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.p 7 7 0 [0,0,-2,-1,2,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 1 9 1 [0,0,0,-1,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 1 8 1 [0,0,0,-1,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 11 1 [-1,0,0,0,0,0],.p 6 4 0 [0,0,-1,-2,1,0],.d 1 5 2 [0,0,-1,0,1,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 3 2 [0,0,-1,1,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 5 2 [0,0,-1,0,1,0],
.d 0 11 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 2 12 1 [0,0,-1,0,0,0],.p 4 3 0 [0,0,-1,0,1,0],.d 0 3 2 [-2,2,1,2,1,0],
.d 2 12 1 [0,0,-1,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 4 3 0 [0,0,0,-1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 3 2 [-2,2,2,1,1,0],.p 4 3 0 [0,0,0,-1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 1 12 1 [0,0,-1,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 1 3 2 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 1 3 2 [0,0,-1,1,0,0],.p 6 3 0 [0,0,0,-1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 1 12 1 [0,0,-1,0,0,0],.p 7 3 0 [0,0,0,-1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 5 2 [0,0,-1,1,0,0],.d 1 12 1 [0,0,-1,0,0,0],
.p 6 4 0 [0,0,-1,1,0],.p 8 3 0 [0,0,-1,1,0],.p 7 3 0 [0,0,-1,1,0,0],
.p 7 27 2 [-2,4,-7,12,7,0],.p 4 3 0 [0,0,-1,0,1,0],.d 1 11 1 [0,0,0,-1,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 11 1 [-1,0,0,0,0,0],
.d 0 9 1 [-1,0,0,0,0,0],.d 0 9 1 [-1,0,0,0,0,0],.d 2 10 1 [0,0,0,-1,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 1 10 1 [0,0,0,-1,0,0],.d 0 7 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 7 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 1 5 2 [0,0,0,-1,1,0],.d 0 7 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.p 6 4 0 [0,0,-1,-2,1,0],.p 7 3 0 [0,0,-1,1,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 6 4 0 [0,0,-1,1,0],.p 11 3 0 [0,0,-1,1,0],
.d 0 7 1 [-1,0,0,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],.d 0 6 1 [-1,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 11 1 [-1,0,0,0,0,0],.p 8 3 0 [0,0,-1,1,0],.d 0 11 1 [-1,0,0,0,0,0],
.p 10 3 0 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 6 1 [-1,0,0,0,0,0],
.p 8 4 0 [0,0,-1,-2,1,0],.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 7 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 4 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 10 1 [-1,0,0,0,0,0],.p 9 4 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 7 1 [-1,0,0,0,0,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 6 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 8 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.p 6 3 0 [0,0,0,-1,1,0],.p 7 3 0 [0,0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.p 9 27 2 [-2,4,-7,12,7,0],
.p 9 3 0 [0,0,-1,1,0,0],.p 8 4 0 [0,0,-1,1,0],.p 9 3 0 [0,0,-1,1,0],
.d 0 8 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.p 8 4 0 [0,0,-1,-2,1,0],
.d 0 12 1 [-1,0,0,0,0,0],.d 0 12 1 [-1,0,0,0,0,0],.d 0 10 1 [-1,0,0,0,0,0],
.d 1 3 2 [0,0,0,-1,1,0],.d 1 3 2 [0,0,-1,0,1,0],.d 0 12 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,1,1,1,0,0,0],
.d 1 8 1 [0,0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 8 1 [-1,1,1,0,0,0],.d 0 8 1 [-1,1,1,0,0,0],.d 0 8 1 [-1,1,1,0,0,0],
.d 0 7 1 [-1,1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,2,3,1,0],.d 0 4 1 [-1,1,1,0,0,0,0],.d 4 8 1 [0,0,0,0,-1,0,0],
.d 0 4 1 [-1,1,1,0,0,0,0],.d 3 4 1 [0,0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,0,-1,0],.d 0 6 1 [-1,1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 4 6 1 [0,0,0,0,-1,0],.d 1 6 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 8 1 [0,0,0,-1,0,0],.p 4 3 0 [0,0,0,-1,1,0],.d 1 3 2 [0,0,0,-1,1,0],
.d 0 3 2 [-2,2,2,1,1,0],.d 1 8 1 [0,0,0,0,-1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 5 9 1 [0,0,0,-1,0,0],.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 2 6 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 4 7 1 [0,0,0,0,-1,0],
.d 0 1 2 [-2,2,2,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 3 8 1 [0,0,0,-1,0,0],
.p 6 3 0 [0,0,0,-1,1,0],.d 3 8 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 4 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 6 1 [-1,1,1,0,0,0],.d 0 7 1 [-1,1,1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 4 1 [0,0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,0,-1,0],.p 4 4 0 [0,0,0,-1,-2,1,0],
.d 1 4 1 [0,0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.p 4 4 0 [0,0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 4 2 [0,0,0,1,-1,-2,0],
.d 1 10 1 [0,0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 2 6 1 [0,0,0,0,-1,0],.p 4 4 0 [0,0,0,-1,1,0],
.p 6 3 0 [0,0,0,-1,1,0],.d 2 9 1 [0,0,0,0,-1,0],.d 3 13 1 [0,-1,0,0,0,0,0],
.d 1 9 1 [0,0,0,0,-1,0,0],.d 0 7 1 [-1,1,0,0,0,0],.d 0 7 1 [-1,1,0,0,0,0],
.d 1 9 1 [0,0,0,-1,-1,-1,0],.d 0 6 1 [-1,1,0,0,0,0,0],.d 0 5 1 [-1,1,0,0,0,0],
.d 0 7 1 [-1,1,0,0,0,0],.p 6 3 0 [0,0,0,-1,1,0],.d 0 9 1 [-1,1,0,0,0,0,0],
.d 1 4 1 [0,0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,0,-1,0],.d 0 6 1 [-1,1,0,0,0,0,0],
.d 3 13 1 [0,-1,0,0,0,0,0],.d 0 6 1 [-1,1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 8 1 [-1,1,0,0,0,0,0],.d 1 8 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,0,-1,0],.d 0 6 1 [-1,1,0,0,0,0,0],
.d 3 13 1 [0,-1,0,0,0,0,0],.d 0 6 1 [-1,1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 8 1 [-1,1,0,0,0,0,0],.d 0 8 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.p 6 4 0 [0,0,0,-1,1,0],.p 7 3 0 [0,0,0,-1,1,0],
.d 0 10 1 [-1,1,0,0,0,0],.d 0 10 1 [-1,1,0,0,0,0],.p 9 3 0 [0,0,0,-1,1,0],
.d 0 5 1 [-1,1,0,0,0,0],.d 0 7 1 [-1,1,0,0,0,0],.d 3 13 1 [0,-1,0,0,0,0,0],
.d 0 6 1 [-1,1,0,0,0,0,0],.d 0 7 1 [-1,1,0,0,0,0],.d 0 7 1 [-1,1,0,0,0,0],
.d 0 9 1 [-1,1,0,0,0,0,0],.d 0 9 1 [-1,1,0,0,0,0],.p 6 4 0 [0,0,0,-1,-2,1,0],
.d 0 10 1 [-1,1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 10 1 [-1,1,0,0,0,0,0],
.p 7 4 0 [0,0,0,-1,1,0],.d 0 10 1 [-1,1,0,0,0,0],.d 1 5 2 [0,0,0,-1,1,0],
.d 2 7 1 [0,0,0,0,-1,0],.d 1 3 2 [0,0,0,-1,1,0],.d 1 3 2 [0,0,0,-1,1,0],
.d 1 5 2 [0,0,0,-1,1,0],.d 3 13 1 [0,-1,0,0,0,0],.d 0 5 1 [-1,1,0,0,0,0],
.d 0 8 1 [-1,1,0,0,0,0],.d 5 13 1 [0,-1,0,0,0,0],.d 3 13 1 [0,-1,0,0,0,0],
.d 0 8 1 [-1,1,0,0,0,0],.d 0 8 1 [-1,1,0,0,0,0],.d 3 13 1 [0,-1,0,0,0,0],
.d 0 8 1 [-1,1,0,0,0,0],.d 0 8 1 [-1,1,0,0,0,0],.d 0 5 1 [-1,1,0,0,0,0],
.d 0 8 1 [-1,1,0,0,0,0],.d 0 10 1 [-1,1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 4 1 [-1,1,1,1,0,0,0],.d 3 4 1 [0,0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 2 6 1 [0,0,0,0,-1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 1 4 1 [0,0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 1 2 [-2,2,2,2,3,1,0],
.d 1 6 1 [0,0,0,0,0,-1,0],.d 0 6 1 [-1,1,1,0,0,0,0],.d 3 11 1 [0,0,-1,0,0,0,0],
.d 0 6 1 [-1,1,1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 0 8 1 [-1,1,1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,0,-1,0],
.d 0 6 1 [-1,1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,1,0],
.d 0 9 1 [-1,1,1,0,0,0],.d 0 9 1 [-1,1,1,0,0,0],.d 0 9 1 [-1,1,1,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],.d 0 5 2 [-2,2,2,1,1,0],
.d 0 3 2 [-2,2,2,1,1,0],.p 4 3 0 [0,0,0,-1,1,0],.d 0 11 1 [-1,1,0,0,0,0],
.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,1,0,0,0,0],.d 0 11 1 [-1,1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 11 1 [-1,1,0,0,0,0],.d 0 11 1 [-1,1,0,0,0,0],.d 7 9 1 [0,0,0,-1,0,0],
.d 0 11 1 [-1,1,0,0,0,0],.d 0 11 1 [-1,1,0,0,0,0],.p 7 3 0 [0,0,0,-1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,1,0,0,0,0],.d 0 11 1 [-1,1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 8 1 [0,0,0,-1,0,0],
.d 1 8 1 [0,0,0,-1,0,0],.d 1 8 1 [0,0,0,-1,0,0],.p 4 25 1 [-1,2,-4,-9,9,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],
.p 4 5 0 [0,0,-1,-2,1,0],.p 6 4 0 [0,0,-1,-2,1,0],.d 0 9 2 [-2,2,1,0,1,0],
.p 7 3 0 [0,0,-1,1,0,0],.p 7 27 1 [-1,2,-7,12,7,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 2 6 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 2 11 1 [0,0,-1,0,0,0],
.d 0 7 2 [-2,2,1,1,0,0],.d 1 6 2 [0,0,-1,-1,-2,0],.d 2 11 1 [0,0,-1,0,0,0],
.d 2 11 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 6 2 [-2,2,1,1,0,0],.d 2 11 1 [0,0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 4 5 0 [0,0,-1,-3,1,0],.p 6 4 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 2 7 1 [0,0,0,0,-1,0],
.d 0 5 1 [-1,1,1,0,0,0],.d 0 5 1 [-1,1,1,0,0,0],.d 0 7 1 [-1,1,1,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 4 5 0 [0,0,-1,-3,1,0],.p 7 3 0 [0,0,-1,1,0,0],
.p 7 24 1 [-1,2,-7,12,7,0],.p 6 23 1 [-1,2,-5,10,5,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 3 2 [0,0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 3 2 [0,0,0,-1,1,0],.d 1 10 1 [0,0,0,-1,0,0],.d 1 10 1 [0,0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 8 11 1 [0,0,-1,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],.p 6 4 0 [0,0,-1,-2,1,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],
.p 4 25 1 [-1,2,-3,-8,8,0],.d 2 9 1 [0,0,0,-1,0,0],.d 2 9 1 [0,0,0,-1,0,0],
.p 4 22 1 [-1,2,-3,-8,8,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 8 1 [0,0,0,0,-1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 5 7 2 [0,0,-1,1,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 9 1 [0,0,0,-1,0,0],.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0],.p 6 4 0 [0,0,-1,1,0],.p 7 3 0 [0,0,-1,1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 5 2 [-2,2,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.p 6 23 1 [-1,2,-3,-8,8,0],.d 6 10 1 [0,0,-1,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.p 7 26 1 [-1,2,-3,-8,8,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],.p 9 3 0 [0,0,-1,1,0,0],
.d 3 4 1 [0,0,0,0,-1,0],.p 8 4 0 [0,0,-1,1,0],.d 0 13 1 [-1,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.p 10 3 0 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],.d 0 13 1 [-1,0,0,0,0,0],
.p 8 4 0 [0,0,-1,-2,1,0],.d 7 10 1 [0,0,0,-1,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 7 9 1 [0,0,0,-1,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 8 9 1 [0,0,0,-1,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],.p 9 22 1 [-1,2,-5,10,5,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 9 25 1 [-1,2,-6,11,6,0],.p 9 3 0 [0,0,-1,1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 6 5 0 [0,0,-1,-2,1,0],
.p 7 4 0 [0,0,-1,-2,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.p 6 23 1 [-1,2,-3,-8,8,0],.p 7 5 0 [0,0,-1,-2,1,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],.p 7 21 1 [-1,2,-3,-8,8,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.p 8 4 0 [0,0,-1,1,0],.p 6 5 0 [0,0,-1,-3,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,3,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 3 2 [0,0,-1,0,1,0],
.d 4 6 2 [0,0,-1,1,0,0],.d 1 11 1 [0,0,-1,0,0,0],.d 1 11 1 [0,0,-1,0,0,0],
.p 6 3 0 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 13 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],
.p 9 3 0 [0,0,-1,1,0],.d 0 13 1 [-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],.d 6 7 1 [0,0,0,-1,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],
.d 0 13 1 [-1,0,0,0,0,0],.d 0 13 1 [-1,0,0,0,0],.d 0 13 1 [-1,0,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 8 1 [0,0,0,-1,0,0],.d 1 8 1 [0,0,0,-1,0,0],
.d 1 8 1 [0,0,0,-1,0,0],.p 4 19 2 [-2,-1,-4,-7,7,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 10 1 [0,0,-1,0,0,0],.d 2 7 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 10 1 [0,0,-1,0,0,0],.p 4 22 1 [-1,-2,-5,-8,5,0],
.p 6 23 1 [-1,-3,-7,-11,6,0],.d 1 10 1 [0,0,-1,0,0,0],.p 7 21 1 [-1,-4,-9,7,-1,0],
.p 7 23 3 [-3,-2,-7,11,7,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 10 1 [0,0,-1,0,0,0],
.p 4 5 0 [0,-1,-2,1,2,0],.d 1 3 3 [0,-1,-2,1,2,0],.d 1 10 1 [0,0,-1,0,0,0],
.d 4 10 1 [0,0,-1,0,0,0],.d 0 5 3 [-3,2,1,1,2,0],.d 0 3 3 [-3,2,1,1,2,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 4 5 0 [0,-1,-2,1,2,0],.d 1 10 1 [0,0,-1,0,0,0],
.d 1 5 3 [0,-1,-2,1,2,0],.d 0 3 1 [-1,1,1,1,1,0],.p 4 22 1 [-1,-2,-5,-13,5,0],
.p 6 24 1 [-1,-3,-7,6,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 3 [0,1,2,-1,-2,0],.d 0 5 1 [-1,1,1,0,0,0],
.d 0 5 1 [-1,1,1,0,0,0],.d 0 7 1 [-1,1,1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 4 4 0 [0,-1,-2,-1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 4 23 1 [-1,-2,-5,-14,5,0],.p 7 23 1 [-1,-4,-9,7,-1,0],.p 7 22 3 [-3,-2,-7,11,7,0],
.p 6 22 3 [-3,-1,-5,10,5,0],.p 4 5 0 [0,-1,-2,1,2,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,1,1,0,0,0],.d 0 10 3 [-3,2,1,1,2,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,-1,0],
.d 1 10 3 [0,-1,-2,-1,0],.d 1 10 3 [0,-1,-2,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 3 2 [0,0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 3 2 [0,0,0,-1,1,0],
.d 1 10 1 [0,0,0,-1,0,0],.d 1 10 1 [0,0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.p 4 4 0 [0,-1,-2,-1,1,0],
.p 6 6 0 [0,-1,-2,-4,1,0],.d 0 10 2 [-2,1,0,0,1,0],.p 7 5 0 [0,-1,-2,1,0,0],
.p 7 25 1 [-1,-4,-9,7,4,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],
.p 4 9 0 [0,-2,-4,1,2,0],.p 6 13 1 [-1,-1,-3,-6,4,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],.p 4 9 1 [-1,0,-1,-3,3,0],
.d 2 9 1 [0,0,0,-1,0,0],.d 2 9 1 [0,0,0,-1,0,0],.p 4 8 1 [-1,0,-1,-3,3,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 8 1 [0,0,0,0,-1,0],
.d 1 12 1 [0,-1,0,0,0,0],.p 4 9 0 [0,-1,-2,-4,1,0],.d 2 7 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.p 4 7 0 [0,-1,-2,-4,1,0],
.p 6 6 0 [0,-1,-2,-4,1,0],.d 0 11 2 [-2,1,0,0,1,0],.p 7 5 0 [0,-1,-2,1,0,0],
.p 7 26 1 [-1,-4,-9,7,4,0],.d 0 1 1 [-1,1,1,1,1,0],.p 6 21 1 [-1,-3,-7,6,3,0],
.p 8 4 0 [0,-1,-2,1,0,0],.p 8 27 1 [-1,-5,-11,8,4,0],.p 8 13 1 [-1,-2,-5,5,2,0],
.p 8 23 1 [-1,-5,-11,8,4,0],.p 8 4 0 [0,-1,-2,1,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 11 2 [0,-1,-2,-1,-2,0],.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 2 [-2,1,0,1,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.p 4 26 1 [-1,-5,-11,-8,8,0],
.d 1 12 1 [0,-1,0,0,0],.d 1 12 1 [0,-1,0,0,0],.d 1 12 1 [0,-1,0,0,0],
.p 6 14 1 [-1,-1,-3,4,0],.p 7 26 3 [-3,-2,-7,11,2,0],.d 1 4 1 [0,0,0,0,-1,0],
.p 9 6 0 [0,-2,2,-1,1,0],.p 9 3 0 [0,-1,1,0,0,0],.p 9 3 0 [0,-1,1,0,0,0],
.p 9 22 1 [-1,-6,9,4,-1,0],.p 9 27 3 [-3,-5,14,7,5,0],.p 9 25 1 [-1,-7,10,5,-1,0],
.p 9 23 2 [-2,-5,11,8,5,0],.p 9 24 3 [-3,-4,13,8,4,0],.p 9 25 1 [-1,-7,10,4,7,0],
.p 4 6 0 [0,-1,1,-2,2,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 1 6 1 [0,0,0,0,-1,0],.p 7 4 0 [0,-1,1,2,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 6 4 0 [0,-1,1,2,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],
.p 6 5 0 [0,1,-1,-2,2,0],.d 4 6 2 [0,-1,1,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 8 2 [-2,1,1,0,0,0],.p 7 6 0 [0,1,-1,-2,2,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 0 9 2 [-2,1,1,0,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 1 7 1 [0,0,0,-1,0,0],.d 6 12 1 [0,-1,0,0,0],.d 1 12 1 [0,-1,0,0,0],
.d 1 12 1 [0,-1,0,0,0],.d 1 12 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],.p 7 28 1 [-1,-7,10,13,7,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 1 9 2 [0,-1,-1,-2,-2,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 5 3 [-3,2,1,2,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 4 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 4 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.p 9 4 0 [0,1,-1,2,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 6 4 0 [0,-1,1,2,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 8 2 [-2,1,1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 8 2 [-2,1,1,0,0,0],
.d 1 12 1 [0,-1,0,0,0,0],.p 6 5 0 [0,1,-1,-2,2,0],.d 3 11 1 [0,0,-1,0,0,0],
.d 0 6 2 [-2,1,1,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],.p 7 5 0 [0,1,-1,-2,2,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0,0],.d 1 12 1 [0,-1,0,0,0,0],
.d 1 12 1 [0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 12 1 [0,-1,0,0,0],.d 1 12 1 [0,-1,0,0,0],.d 1 12 1 [0,-1,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.p 6 3 0 [0,0,-1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 10 1 [0,0,-1,0,0],
.d 1 5 2 [0,0,-1,1,0],.d 1 10 1 [0,0,-1,0,0],.d 1 10 1 [0,0,-1,0,0],
.d 7 11 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 6 10 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.p 4 9 0 [0,-2,-1,-5,2,0],
.p 6 7 0 [0,-1,-4,1,0],.d 2 4 2 [0,0,-1,1,0],.d 2 10 1 [0,0,-1,0,0],
.d 2 10 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 7 10 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.p 4 7 0 [0,-1,-3,-5,1,0],
.p 6 6 0 [0,-1,-3,1,0],.d 3 10 1 [0,0,-1,0,0],.d 3 10 1 [0,0,-1,0,0],
.d 3 10 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 4 9 0 [0,-2,-1,-5,2,0],.p 7 5 0 [0,-1,-3,1,0,0],
.p 7 23 1 [-1,-4,-13,7,4,0],.p 6 24 1 [-1,-3,-13,6,3,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 8 3 0 [0,0,-1,1,0],.p 6 28 3 [-3,-2,-9,11,0],.p 8 4 0 [0,-1,1,0,0],
.p 8 28 1 [-1,-5,8,4,0],.p 8 14 1 [-1,-2,5,2,0],.p 8 24 1 [-1,-5,8,4,0],
.p 8 4 0 [0,-1,1,0,0],.d 8 10 1 [0,0,-1,0,0],.p 4 9 0 [0,-2,1,2,0],
.d 4 9 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 4 8 0 [0,-1,-3,-6,1,0],
.p 6 7 0 [0,-2,1,2,0],.p 7 27 2 [-2,-3,-11,9,3,0],.p 9 28 2 [-2,-5,11,3,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 8 10 1 [0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 9 11 1 [0,0,-1,0,0],.d 5 11 1 [0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],.p 4 9 0 [0,-2,-1,2,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 9 1 [0,0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 8 1 [0,0,0,-1,0,0],.d 1 8 1 [0,0,0,-1,0,0],.d 1 8 1 [0,0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 6 4 0 [0,0,-1,-2,1,0],.p 7 3 0 [0,0,-1,1,0,0],
.p 7 28 3 [-3,2,-7,11,7,0],.d 0 3 1 [-1,1,1,1,1,0],.d 2 12 1 [0,0,-1,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],.p 4 25 1 [-1,-5,-8,-2,8,0],
.d 2 12 1 [0,0,-1,0,0,0],.d 1 3 2 [0,0,-1,1,0,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 2 12 1 [0,0,-1,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 6 4 0 [0,-1,0,-2,1,0],.d 1 11 1 [0,-1,-1,0,-1,0],
.d 0 5 2 [-2,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 11 1 [-1,0,0,1,1,0],.p 6 4 0 [0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 10 1 [0,-1,-1,-1,0,0],.d 1 10 1 [0,-1,-1,-1,0,0],
.d 1 10 1 [0,-1,-1,-1,0,0],.p 4 23 1 [-1,-5,-2,-8,8,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,0,-1,0,0,0],.d 2 7 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 12 1 [0,0,-1,0,0,0],.d 1 3 2 [0,0,-1,1,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.p 7 5 0 [0,-2,-1,2,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 5 4 [-4,2,3,2,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 5 3 [-3,1,2,2,1,0],.d 1 12 1 [0,0,-1,0,0,0],
.d 4 12 1 [0,0,-1,0,0,0],.d 1 3 3 [0,-1,-2,1,2,0],.d 1 5 3 [0,-1,-2,1,2,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 12 1 [0,0,-1,0,0,0],
.d 0 3 3 [-3,1,2,2,1,0],.p 6 4 0 [0,0,-1,1,0],.p 7 3 0 [0,0,-1,1,0,0],
.p 7 26 3 [-3,2,-7,11,7,0],.p 6 28 2 [-2,-1,-9,7,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 11 1 [0,0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 4 6 2 [0,0,-1,1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 2 10 1 [0,0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 10 1 [0,0,0,-1,0,0],.d 1 10 1 [0,0,0,-1,0,0],
.d 1 10 1 [0,0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 4 6 1 [0,0,0,0,-1,0],.d 7 12 1 [0,0,-1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 4 6 2 [0,0,-1,1,0,0],.d 2 11 1 [0,0,-1,0,0,0],
.d 1 4 1 [0,-1,-1,0,-1,0],.d 4 12 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,0,0,1,1,0],
.d 4 12 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,0,0,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 2 6 1 [0,0,0,0,-1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 4 6 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 8 1 [0,0,0,-1,0,0],
.d 7 11 1 [0,0,-1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 4 11 1 [0,0,-1,0,0,0],.p 6 25 1 [-1,-4,-8,-12,7,0],.d 1 4 1 [0,-1,-1,0,-1,0],
.d 4 11 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,0,0,1,1,0],.d 4 11 1 [0,0,-1,0,0,0],
.d 0 1 1 [-1,0,0,1,1,0],.p 4 23 1 [-1,-5,-2,-8,8,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 9 2 [0,0,1,-1,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 2 8 1 [0,0,0,-1,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 4 6 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 6 10 1 [0,0,-1,0,0,0],.d 2 4 3 [0,-2,-1,2,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 3 [-3,1,2,2,1,0],
.d 0 1 3 [-3,1,2,2,1,0],.p 9 3 0 [0,0,-1,1,0,0],.d 3 6 1 [0,0,0,0,-1,0],
.p 8 4 0 [0,0,-1,1,0],.p 6 28 1 [-1,-4,-8,7,0],.p 7 25 1 [-1,-5,-10,8,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 10 13 1 [0,-1,0,0,0,0],.d 6 7 1 [0,0,0,-1,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 3 11 3 [0,-1,-2,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 6 9 1 [0,0,0,-1,0,0],
.p 6 6 0 [0,-1,-2,-4,1,0],.p 10 3 0 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,-1,0],.p 8 4 0 [0,0,-1,-2,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 5 10 1 [0,0,0,-1,0,0],.d 4 10 1 [0,0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 10 1 [0,0,0,-1,0,0],.d 8 11 1 [0,0,-1,0,0,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 5 9 1 [0,0,0,-1,0,0],.p 6 6 0 [0,-1,-2,-4,1,0],.p 7 5 0 [0,-1,-2,1,0,0],
.p 9 4 0 [0,-1,-2,1,0,0],.p 9 4 0 [0,-1,-2,1,0,0],.p 9 25 1 [-1,-6,-12,9,5,0],
.p 8 4 0 [0,-1,-2,1,0,0],.p 8 25 1 [-1,-5,-10,8,4,0],.d 3 12 2 [0,-1,-2,-1,-2,0],
.d 2 13 1 [0,-1,0,0,0,0],.p 9 4 0 [0,0,-1,1,0],.d 0 5 2 [-2,1,1,1,0],
.p 10 3 0 [0,-1,1,0,0,0],.p 10 3 0 [0,-1,1,0,0,0],.p 10 27 1 [-1,-8,11,6,-1,0],
.p 10 3 0 [0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 4 [-4,1,3,2,2,0],.d 7 9 2 [0,-1,1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 5 13 1 [0,-1,0,0,0,0],.d 5 9 1 [0,0,0,-1,0,0],
.d 2 13 1 [0,-1,0,0,0,0],.d 3 6 1 [0,0,0,0,-1,0],.d 5 13 1 [0,-1,0,0,0,0],
.d 2 13 1 [0,-1,0,0,0,0],.d 3 10 2 [0,-1,-1,-2,-2,0],.d 6 9 2 [0,-1,-1,-2,0,0],
.d 4 9 2 [0,-1,-1,-2,0,0],.d 5 13 1 [0,-1,0,0,0,0],.d 5 13 1 [0,-1,0,0,0,0],
.p 10 28 1 [-1,10,-7,13,7,0],.d 3 4 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,-1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 3 9 2 [0,-1,-1,-2,-2,0],
.d 2 13 1 [0,-1,0,0,0,0],.d 5 13 1 [0,-1,0,0,0,0],.d 7 13 1 [0,-1,0,0,0],
.d 1 5 2 [0,0,-1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 12 1 [0,0,-1,0,0,0],.d 1 12 1 [0,0,-1,0,0],.d 1 5 2 [0,0,-1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.p 6 7 0 [0,-2,-1,2,0],
.p 7 5 0 [0,-1,-3,1,0,0],.p 9 4 0 [0,-1,1,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 8 1 [0,0,0,-1,0,0],.p 4 8 1 [-1,0,-1,-3,3,0],
.d 1 6 3 [0,1,-1,-2,-1,0],.d 0 10 2 [-2,1,0,0,1,0],.p 4 8 1 [-1,0,-1,-3,3,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 8 1 [0,0,0,0,-1,0],
.d 3 6 1 [0,0,0,0,-1,0],.p 4 27 1 [-1,-2,-5,-11,5,0],.d 2 7 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],.p 4 25 1 [-1,-2,-5,-11,5,0],
.p 6 27 1 [-1,-3,-7,-15,6,0],.d 2 8 1 [0,0,0,-1,0,0],.p 7 26 1 [-1,-4,-9,7,-1,0],
.p 7 28 3 [-3,-2,-7,11,7,0],.p 6 5 0 [0,-1,-2,1,-1,0],.p 6 23 3 [-3,-1,-5,10,5,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 7 3 [0,-1,-2,1,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 11 1 [0,0,-1,0,0,0],.d 0 10 2 [-2,1,0,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 10 2 [0,-1,-2,-1,-2,0],.d 0 5 4 [-4,3,2,1,2,0],.d 2 11 1 [0,0,-1,0,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 4 6 0 [0,-1,-2,1,2,0],.d 2 11 1 [0,0,-1,0,0,0],
.d 2 11 1 [0,0,-1,0,0,0],.d 1 8 1 [0,0,0,-1,0],.d 2 8 1 [0,0,0,-1,0],
.d 3 8 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 4 25 1 [-1,-2,-5,-16,5,0],
.p 6 28 1 [-1,-3,-7,6,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 3 [0,1,2,-1,-2,0],
.d 0 5 1 [-1,1,1,0,0,0],.d 0 5 1 [-1,1,1,0,0,0],.d 0 7 1 [-1,1,1,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 4 4 0 [0,-1,-2,-1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 4 23 1 [-1,-2,-5,-14,5,0],.p 7 23 1 [-1,-4,-9,7,-1,0],
.p 7 22 3 [-3,-2,-7,11,7,0],.p 6 22 3 [-3,-1,-5,10,5,0],.p 4 5 0 [0,-1,-2,1,2,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,1,1,0,0,0],
.d 0 8 3 [-3,2,1,1,2,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,-1,0],.d 1 8 3 [0,-1,-2,-1,0],.d 1 8 3 [0,-1,-2,-1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 3 2 [0,0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 10 1 [0,0,0,-1,0,0],.d 2 7 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 1 3 2 [0,0,0,-1,1,0],.p 4 4 0 [0,-1,-2,-1,1,0],
.d 0 5 3 [-3,2,1,2,1,0],.d 0 8 2 [-2,1,0,0,1,0],.d 1 8 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 4 10 1 [0,0,0,-1,0,0],.d 2 9 1 [0,0,0,-1,0,0],
.d 3 13 1 [0,-1,0,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 4 9 1 [0,0,0,-1,0,0],
.d 2 7 3 [0,-1,-2,-1,-2,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 12 1 [0,-1,-1,-1,0,0],.d 8 11 1 [0,0,-1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 5 9 1 [0,0,0,-1,0,0],
.p 6 25 1 [-1,-3,-7,-14,6,0],.p 7 25 1 [-1,-4,-9,7,-1,0],.d 5 11 1 [0,0,-1,0,0,0],
.d 2 9 3 [0,-1,-2,-2,-1,0],.d 5 11 1 [0,0,-1,0,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],.p 4 23 2 [-2,-1,-4,-7,7,0],
.d 2 9 1 [0,0,0,-1,0,0],.d 2 9 1 [0,0,0,-1,0,0],.p 4 19 2 [-2,-1,-4,-7,7,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 8 1 [0,0,0,0,-1,0],
.d 5 9 1 [0,0,0,-1,0,0],.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 2 8 1 [0,0,0,-1,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 4 6 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 5 10 1 [0,0,-1,0,0,0],.d 0 1 3 [-3,2,1,1,2,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 2 8 3 [0,-1,-2,-2,-1,0],
.d 2 4 3 [0,-1,-2,1,2,0],.d 0 3 1 [-1,1,1,1,1,0],.p 4 4 0 [0,-1,-2,-1,1,0],
.p 6 24 1 [-1,-3,-7,6,0],.p 7 22 1 [-1,-4,-9,7,-1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 2 [-2,2,2,3,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 4 8 1 [0,0,0,-1,0,0],.d 6 7 1 [0,0,0,-1,0,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 3 [-3,2,1,1,2,0],
.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 6 1 [0,0,0,-1,0],.d 2 10 3 [0,-1,-2,-1,0],.d 2 10 3 [0,-1,-2,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 8 1 [0,0,0,-1,0,0],.d 1 6 1 [0,0,0,0,-1,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 2 [-2,1,1,1,1,0],.p 6 26 1 [-1,5,-2,-9,9,0],
.d 1 4 2 [0,-1,-1,-1,-2,0],.d 5 6 1 [0,0,0,0,-1,0],.p 7 28 1 [-1,5,-2,-9,9,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 4 7 1 [0,0,0,0,-1,0],.d 4 6 1 [0,0,0,0,-1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 3 4 1 [0,0,0,0,-1,0],.d 10 13 1 [0,-1,0,0,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 8 5 0 [0,1,-1,2,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 8 4 0 [0,1,-1,2,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 6 7 1 [0,0,0,-1,0,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 7 9 2 [0,-1,1,0,0,0],.d 4 11 1 [0,0,-1,0,0,0],
.d 7 10 1 [0,0,0,-1,0,0],.d 5 10 1 [0,0,0,-1,0,0],.d 0 1 4 [-4,2,2,1,3,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 2 [-2,1,1,1,1,0],
.d 5 12 1 [0,-1,0,0,0,0],.d 3 8 1 [0,0,-1,-1,-1,0],.d 2 12 1 [0,-1,0,0,0,0],
.d 5 12 1 [0,-1,0,0,0,0],.d 3 8 1 [0,0,-1,-1,-1,0],.d 2 12 1 [0,-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 2 12 1 [0,-1,0,0,0,0],.d 3 10 1 [0,0,-1,-1,-1,0],
.d 2 12 1 [0,-1,0,0,0,0],.p 9 4 0 [0,1,-1,2,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 9 4 0 [0,1,-1,2,1,0],.d 3 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 4 6 1 [0,0,0,0,-1,0],
.p 6 6 0 [0,1,-1,-2,2,0],.d 3 11 1 [0,0,-1,0,0,0],.d 3 8 1 [0,0,0,0,-1,0],
.d 2 12 1 [0,-1,0,0,0,0],.p 7 5 0 [0,1,-1,-2,2,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 4 7 1 [0,0,0,0,-1,0],.d 2 12 1 [0,-1,0,0,0,0],.d 6 12 1 [0,-1,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 2 12 1 [0,-1,0,0,0],
.d 2 12 1 [0,-1,0,0,0],.d 2 12 1 [0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 7 1 [0,0,0,-1,0,0],.d 7 11 1 [0,0,-1,0,0],.d 2 8 1 [0,0,0,-1,0],
.d 1 3 2 [0,0,-1,1,0],.d 1 5 2 [0,0,-1,1,0],.p 6 4 0 [0,-1,0,1,0],
.p 8 3 0 [0,-1,0,1,0],.p 7 3 0 [0,-1,0,1,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 11 1 [0,0,-1,0,0,0],.d 4 11 1 [0,0,-1,0,0,0],
.p 7 5 0 [0,-2,-1,2,1,0],.p 6 6 0 [0,-2,-1,2,1,0],.d 1 11 1 [0,0,-1,0,0,0],
.p 6 3 0 [0,0,-1,1,0],.p 4 28 3 [-3,1,-8,8,0],.d 2 9 1 [0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 9 1 [0,0,0,-1,0,0],.d 7 10 1 [0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,-1,0],.d 2 10 1 [0,0,-1,0,0],.d 4 11 1 [0,0,-1,0,0,0],
.d 2 10 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 3 [-3,2,1,2,4,0],
.d 8 10 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.p 6 28 2 [-2,-3,-11,9,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 3 10 1 [0,0,-1,0,0],.d 9 11 1 [0,0,-1,0,0],
.p 6 7 0 [0,-1,-3,1,0],.p 9 3 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.p 6 6 0 [0,-1,-3,1,0],.p 7 5 0 [0,-1,-3,1,0,0],.d 4 10 1 [0,0,-1,0,0],
.p 9 4 0 [0,-1,1,0,0],.p 9 28 1 [-1,-6,9,5,0],.d 0 1 1 [-1,1,1,1,0],
.p 8 4 0 [0,-1,1,0,0],.d 4 7 1 [0,0,0,-1,0],.p 8 24 1 [-1,-5,8,4,0],
.p 10 3 0 [0,-1,1,0,0,0],.p 10 3 0 [0,-1,1,0,0,0],.p 10 28 2 [-2,-7,13,5,0],
.p 10 24 1 [-1,-8,11,6,-1,0],.p 9 3 0 [0,-1,1,0,0,0],.p 9 23 1 [-1,-6,9,4,-1,0],
.d 0 1 2 [-2,1,1,1,0],.d 8 10 1 [0,0,-1,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 1 8 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 11 3 [0,1,-1,-1,-2,0],.d 1 9 1 [0,0,-1,0,0,0],
.d 1 9 1 [0,0,-1,0,0,0],.d 1 9 1 [0,0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 4 8 1 [0,0,0,-1,0,0],.d 1 4 1 [0,0,0,0,-1,0],.p 7 4 0 [0,1,-1,2,1,0],
.p 6 5 0 [0,1,-1,2,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 4 1 [-1,1,1,0,0,0],.d 0 8 3 [-3,2,1,1,2,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,-1,0],
.d 1 8 3 [0,-1,-2,-1,0],.d 1 8 3 [0,-1,-2,-1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 6 1 [0,0,0,0,-1,0],.p 4 28 1 [-1,5,-2,-9,9,0],
.d 2 9 1 [0,0,0,-1,0,0],.d 0 7 2 [-2,1,1,1,0,0],.p 4 26 1 [-1,5,-2,-9,9,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 8 1 [0,0,0,0,-1,0],
.d 3 8 2 [0,-1,-1,-1,-2,0],.d 0 5 2 [-2,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 2 8 1 [0,0,0,-1,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 4 6 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 5 10 1 [0,0,-1,0,0,0],.d 0 1 3 [-3,2,1,1,2,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 11 3 [0,1,-1,-1,-2,0],
.d 2 10 1 [0,0,-1,0,0,0],.d 1 6 1 [0,0,0,0,-1,0],.d 1 9 1 [0,0,0,-1,0,0],
.d 11 12 1 [0,-1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 2 [-2,2,2,3,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 4 8 1 [0,0,0,-1,0,0],.d 6 7 1 [0,0,0,-1,0,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 11 3 [-3,2,1,1,2,0],
.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 6 1 [0,0,0,-1,0],.d 2 8 3 [0,-1,-2,-1,0],.d 2 8 3 [0,-1,-2,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 7 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 8 1 [0,0,0,-1,0,0],.d 1 6 1 [0,0,0,0,-1,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 8 1 [0,0,0,-1,0,0],.p 6 19 2 [-2,-1,-4,-7,7,0],
.d 6 10 1 [0,0,-1,0,0,0],.d 3 10 1 [0,0,-1,0,0,0],.p 7 23 2 [-2,-1,-4,-7,7,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 4 7 1 [0,0,0,0,-1,0],.d 3 10 1 [0,0,-1,0,0,0],
.p 9 22 1 [-1,-4,-9,7,-1,0],.p 9 4 0 [0,-1,-2,1,-1,0],.p 8 24 1 [-1,-3,-7,6,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 8 22 3 [-3,-1,-5,10,5,0],.p 8 4 0 [0,-1,-2,1,-1,0],
.p 8 22 3 [-3,-2,-7,11,7,0],.p 8 23 1 [-1,-4,-9,7,-1,0],.p 6 23 1 [-1,-2,-5,-14,5,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 10 25 1 [-1,-4,-9,7,-1,0],
.p 10 4 0 [0,-1,-2,1,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 8 12 1 [0,-1,0,0,0,0],.p 8 25 1 [-1,-3,-7,-14,6,0],
.d 7 10 1 [0,0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 5 2 [0,0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 5 2 [0,0,0,-1,1,0],
.d 6 12 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 12 1 [0,-1,0,0,0,0],
.d 6 12 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 12 1 [0,-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 12 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 3 12 1 [0,-1,0,0,0,0],.p 9 23 3 [-3,-1,-5,10,5,0],.p 9 5 0 [0,-1,-2,1,-1,0],
.p 9 28 3 [-3,-2,-7,11,7,0],.p 9 26 1 [-1,-4,-9,7,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 6 25 1 [-1,-2,-5,-11,5,0],.p 7 27 1 [-1,-3,-7,-15,6,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 4 6 1 [0,0,0,0,-1,0],
.p 6 8 1 [-1,0,-1,-3,3,0],.p 7 27 1 [-1,-2,-5,-11,5,0],.d 3 8 1 [0,0,0,0,-1,0],
.d 3 12 1 [0,-1,0,0,0,0],.p 7 8 1 [-1,0,-1,-3,3,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 4 7 1 [0,0,0,0,-1,0],.d 3 12 1 [0,-1,0,0,0,0],.p 8 28 1 [-1,-3,-7,6,0],
.p 6 25 1 [-1,-2,-5,-16,5,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 12 1 [0,-1,0,0,0],
.d 3 12 1 [0,-1,0,0,0],.d 3 12 1 [0,-1,0,0,0],.p 11 23 1 [-1,-6,9,4,-1,0],
.p 11 6 0 [0,-2,2,1,-1,0],.p 11 3 0 [0,-1,1,0,0,0],.p 11 3 0 [0,-1,1,0,0,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 0 1 3 [-3,2,4,1,2,0],.d 4 9 1 [0,0,-1,0,0,0],
.d 1 9 1 [0,0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 9 1 [0,0,-1,0,0,0],
.d 0 5 2 [-2,1,1,1,0],.p 10 24 1 [-1,-5,8,4,0],.p 10 4 0 [0,-1,1,0,0],
.d 2 6 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,0],.d 3 6 1 [0,0,0,-1,0],
.p 10 4 0 [0,-1,1,0,0],.p 11 24 1 [-1,-8,11,6,-1,0],.p 11 5 0 [0,-2,2,1,-1,0],
.p 11 28 2 [-2,-7,13,5,0],.p 11 3 0 [0,-1,1,0,0,0],.p 11 3 0 [0,-1,1,0,0,0],
.d 6 7 1 [0,0,0,-1,0,0],.p 11 3 0 [0,-1,1,0,0],.p 10 28 1 [-1,-6,9,5,0],
.p 10 4 0 [0,-1,1,0,0],.p 9 5 0 [0,-1,-3,1,0,0],.d 1 7 1 [0,0,0,-1,0,0],
.p 8 6 0 [0,-1,-3,1,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 6 3 0 [0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 3 7 2 [0,0,-1,1,0],.p 8 7 0 [0,-2,1,2,0],
.d 7 11 1 [0,0,-1,0,0],.p 9 28 2 [-2,-3,-11,9,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 6 10 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 4 6 2 [0,0,-1,1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 7 10 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 5 10 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 8 28 3 [-3,1,-8,8,0],.p 8 3 0 [0,0,-1,1,0],.d 8 10 1 [0,0,-1,0,0],
.d 6 9 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 5 6 1 [0,0,0,-1,0],
.p 12 3 0 [0,-1,1,0,0],.p 12 27 1 [-1,-8,11,6,-1,0],.p 12 5 0 [0,-2,2,1,-1,0],
.p 12 3 0 [0,-1,1,0,0,0],.p 12 3 0 [0,-1,1,0,0,0],.d 0 1 2 [-2,1,1,1,0],
.d 3 4 1 [0,0,0,0,-1,0],.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 4 8 1 [0,0,0,-1,0,0],.d 11 13 1 [0,-1,0,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 1 8 1 [0,0,0,-1,0],
.p 10 25 1 [-1,-5,-10,8,4,0],.p 10 4 0 [0,-1,-2,1,0,0],.d 1 8 1 [0,0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 8 1 [0,0,0,-1,0,0],.p 10 4 0 [0,-1,-2,1,0,0],
.p 9 5 0 [0,-1,-2,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 10 25 1 [-1,-6,-12,9,5,0],.p 10 4 0 [0,-1,-2,1,0,0],
.p 10 4 0 [0,-1,-2,1,0,0],.d 2 9 1 [0,0,0,-1,0,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 9 12 1 [0,0,-1,0,0,0],.p 8 6 0 [0,-1,-2,-4,1,0],.d 6 9 1 [0,0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 3 9 1 [0,0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 8 1 [0,0,0,-1,0,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 7 9 1 [0,0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 6 4 0 [0,0,-1,-2,1,0],.p 7 3 0 [0,0,-1,1,0,0],
.d 6 8 2 [0,0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 4 12 1 [0,0,-1,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 4 6 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 4 12 1 [0,0,-1,0,0,0],.p 6 4 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 2 7 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 2 8 1 [0,0,0,-1,0,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 3 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 10 1 [0,-1,-1,-1,0,0],.p 6 23 1 [-1,-5,-2,-8,8,0],.d 6 8 2 [0,0,-1,1,0,0],
.d 3 12 1 [0,0,-1,0,0,0],.p 7 25 1 [-1,-5,-2,-8,8,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 4 7 1 [0,0,0,0,-1,0],.d 3 12 1 [0,0,-1,0,0,0],.p 9 25 1 [-1,-5,-10,8,-1,0],
.d 1 7 1 [0,0,0,-1,0,0],.p 8 28 1 [-1,-4,-8,7,0],.p 6 4 0 [0,0,-1,1,0],
.p 7 3 0 [0,0,-1,1,0,0],.p 8 6 0 [0,-1,-2,-4,1,0],.d 6 11 1 [0,0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 3 11 1 [0,0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 6 1 [0,0,0,0,-1,0],.d 9 11 1 [0,0,-1,0,0,0],.p 8 25 1 [-1,-4,-8,-12,7,0],
.d 7 10 1 [0,0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 4 10 1 [0,0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 10 1 [0,0,0,-1,0,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 10 11 1 [0,0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 4 6 1 [0,0,0,0,-1,0],.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 6 23 1 [-1,-5,-2,-8,8,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 9 2 [0,0,1,-1,-1,0],.p 9 28 2 [-2,-1,-9,7,0],
.p 9 26 3 [-3,2,-7,11,7,0],.p 9 3 0 [0,0,-1,1,0,0],.p 8 4 0 [0,0,-1,1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 10 28 3 [-3,2,-7,11,7,0],.p 10 3 0 [0,0,-1,1,0,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 8 4 0 [0,0,-1,-2,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 9 4 0 [0,0,-1,1,0],
.p 11 4 0 [0,-1,1,0,0],.d 5 6 1 [0,0,0,-1,0],.d 3 7 2 [0,0,-1,1,0],
.p 9 5 0 [0,-1,-3,1,0,0],.d 1 7 1 [0,0,0,-1,0,0],.p 8 7 0 [0,-1,-4,1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 3 7 2 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 11 25 1 [-1,-7,10,4,7,0],
.p 11 3 0 [0,-1,1,0,0,0],.p 11 24 3 [-3,-4,13,8,4,0],.p 11 6 0 [0,-2,2,1,-1,0],
.p 11 23 2 [-2,-5,11,8,5,0],.p 11 25 1 [-1,-7,10,5,-1,0],.p 11 27 3 [-3,-5,14,7,5,0],
.p 11 22 1 [-1,-6,9,4,-1,0],.p 11 3 0 [0,-1,1,0,0,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 9 3 [-3,2,1,1,2,0],
.d 0 6 1 [-1,1,1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 2 6 1 [0,0,0,-1,0],.d 2 8 3 [0,-1,-2,-1,0],.d 2 8 3 [0,-1,-2,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 8 21 1 [-1,-3,-7,6,3,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 9 4 0 [0,-1,-2,1,0,0],.p 9 13 1 [-1,-2,-5,5,2,0],.p 9 23 1 [-1,-5,-11,8,4,0],
.p 9 4 0 [0,-1,-2,1,0,0],.p 9 27 1 [-1,-5,-11,8,4,0],.d 2 8 1 [0,0,0,-1,0,0],
.p 8 26 1 [-1,-4,-9,7,4,0],.p 8 5 0 [0,-1,-2,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 6 7 0 [0,-1,-2,-4,1,0],.p 7 6 0 [0,-1,-2,-4,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 3 8 1 [0,0,0,-1,0,0],
.p 6 8 1 [-1,0,-1,-3,3,0],.p 6 9 0 [0,-2,-4,1,2,0],.d 3 8 1 [0,0,0,0,-1,0],
.d 5 6 1 [0,0,0,0,-1,0],.p 7 9 1 [-1,0,-1,-3,3,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 4 7 1 [0,0,0,0,-1,0],.d 4 6 1 [0,0,0,0,-1,0],.p 9 26 3 [-3,-2,-7,11,2,0],
.p 9 26 1 [-1,-5,-11,8,-8,0],.p 8 14 1 [-1,-1,-3,4,0],.d 3 8 1 [0,0,0,-1,0],
.d 4 8 1 [0,0,0,-1,0],.d 5 8 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.p 8 22 3 [-3,-1,-5,10,5,0],.p 8 4 0 [0,-1,-2,1,-1,0],.p 8 22 3 [-3,-2,-7,11,7,0],
.p 8 23 1 [-1,-4,-9,7,-1,0],.p 6 23 1 [-1,-2,-5,-14,5,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 9 25 1 [-1,-4,-9,7,4,0],.p 9 5 0 [0,-1,-2,1,0,0],
.p 8 13 1 [-1,-1,-3,-6,4,0],.p 6 9 0 [0,-1,-2,-4,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 3 5 2 [0,0,0,-1,1,0],.p 6 8 0 [0,-1,-2,-5,1,0],
.p 7 6 0 [0,-1,-2,-4,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 4 7 1 [0,0,0,0,-1,0],
.d 3 5 2 [0,0,0,-1,1,0],.d 3 8 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 5 13 1 [0,-1,0,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 9 23 3 [-3,-2,-7,11,7,0],.p 9 21 1 [-1,-4,-9,7,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 6 22 1 [-1,-2,-5,-8,5,0],
.p 7 23 1 [-1,-3,-7,-11,6,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 4 6 1 [0,0,0,0,-1,0],.p 6 19 2 [-2,-1,-4,-7,7,0],.d 3 8 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 4 7 1 [0,0,0,0,-1,0],.p 8 24 1 [-1,-3,-7,6,0],
.p 6 22 1 [-1,-2,-5,-13,5,0],.d 0 1 1 [-1,1,1,1,1,0],.p 11 28 2 [-2,-5,11,3,0],
.p 10 4 0 [0,-1,1,0,0],.p 10 14 1 [-1,-2,5,2,0],.p 10 24 1 [-1,-5,8,4,0],
.p 10 4 0 [0,-1,1,0,0],.p 10 28 1 [-1,-5,8,4,0],.d 4 6 1 [0,0,0,-1,0],
.p 9 27 2 [-2,-3,-11,9,3,0],.p 6 9 0 [0,-1,-4,1,0],.p 7 7 0 [0,-1,-3,1,0],
.p 6 8 0 [0,-1,-3,-6,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 7 11 1 [0,0,-1,0,0],
.d 4 8 1 [0,0,0,-1,0],.d 3 5 2 [0,0,-1,1,0],.d 3 7 2 [0,0,-1,1,0],
.p 8 24 1 [-1,-3,-13,6,3,0],.d 0 3 1 [-1,1,1,1,1,0],.p 8 23 1 [-1,-4,-13,7,4,0],
.p 8 5 0 [0,-1,-3,1,0,0],.p 6 9 0 [0,-2,-1,-5,2,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 8 28 3 [-3,-2,-9,11,0],
.p 6 3 0 [0,0,-1,1,0],.p 8 6 0 [0,-1,-3,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 4 9 1 [0,0,0,-1,0],.p 6 7 0 [0,-1,-3,-5,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 7 10 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.p 8 7 0 [0,-2,-1,2,0],
.d 0 3 1 [-1,1,1,1,0],.p 6 9 0 [0,-2,-1,-5,2,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 8 10 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 9 11 1 [0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,0],.p 9 3 0 [0,0,-1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 6 9 0 [0,-1,-5,1,0],.d 3 8 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 2 [-2,2,2,3,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 9 1 [0,0,-1,0,0,0],.d 4 9 1 [0,0,-1,0,0,0],
.d 1 3 3 [0,-1,-2,1,2,0],.d 1 3 3 [0,-1,-2,1,2,0],.p 6 24 1 [-1,-4,-9,8,0],
.d 0 1 1 [-1,1,1,1,0],.d 2 6 1 [0,0,0,-1,0],.d 3 6 1 [0,0,0,-1,0],
.d 4 6 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.p 6 5 0 [0,-1,-2,1,0],
.p 7 4 0 [0,-1,-2,1,0,0],.p 7 26 2 [-2,-5,-12,8,5,0],.d 1 5 2 [0,-1,0,1,0],
.d 1 5 2 [0,-1,0,1,0],.d 1 7 2 [0,-1,0,1,0],.p 9 26 1 [-1,-7,11,6,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0],
.d 1 3 2 [0,-1,1,0,0],.d 1 3 2 [0,-1,1,0,0],.d 1 3 2 [0,-1,1,0,0],
.d 3 11 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0],
.d 1 5 2 [0,-1,1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 12 1 [0,-1,0,0,0],.d 1 12 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 1 5 2 [0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,0],.p 6 3 0 [0,-1,0,1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 12 1 [0,-1,0,0,0],
.d 1 12 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 5 2 [0,-1,1,0,0],
.d 1 12 1 [0,-1,0,0,0],.d 1 7 2 [0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.p 6 5 0 [0,-1,-3,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.p 6 27 1 [-1,-4,-9,8,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 2 11 1 [0,0,-1,0,0],.d 2 11 1 [0,0,-1,0,0],
.d 2 11 1 [0,0,-1,0,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,3,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 11 1 [0,0,-1,0,0,0],
.d 4 11 1 [0,0,-1,0,0,0],.d 1 3 3 [0,-1,-2,1,2,0],.d 1 3 3 [0,-1,-2,1,2,0],
.p 6 24 1 [-1,-4,-9,8,0],.d 0 1 1 [-1,1,1,1,0],.d 2 6 1 [0,0,0,-1,0],
.d 3 6 1 [0,0,0,-1,0],.d 4 6 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],.d 2 7 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 4 6 1 [0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,-1,0],.d 7 11 1 [0,0,-1,0,0,0],.d 3 4 1 [0,0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 3 4 2 [0,0,1,-1,-2,0],.d 9 13 1 [0,-1,0,0,0],
.p 6 3 0 [0,0,-1,1,0],.d 3 11 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 2 12 1 [0,-1,0,0,0],.d 4 6 2 [0,-1,0,1,0,0],.d 2 4 2 [0,-1,1,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 7 9 2 [0,-1,1,0,0,0],
.d 7 9 2 [0,-1,1,0,0,0],.d 2 12 1 [0,-1,0,0,0],.d 4 13 1 [0,-1,0,0,0,0],
.d 2 11 2 [0,-1,-1,0,0],.d 0 3 1 [-1,1,1,1,0],.p 9 3 0 [0,0,-1,1,0],
.d 2 12 1 [0,-1,0,0,0],.d 2 10 2 [0,-1,-1,0,0],.d 4 13 1 [0,-1,0,0,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 1 11 1 [0,0,-1,0,0],.p 9 3 0 [0,-1,1,0,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 1 3 2 [0,0,-1,0,1,0],.d 4 6 2 [0,0,-1,1,0,0],
.d 1 9 1 [0,0,-1,0,0,0],.d 1 9 1 [0,0,-1,0,0,0],.d 11 12 1 [0,-1,0,0,0],
.d 0 1 1 [-1,1,1,1,0],.d 2 6 1 [0,0,0,-1,0],.d 3 6 1 [0,0,0,-1,0],
.d 4 6 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 3 6 1 [0,0,0,0,-1,0],.d 2 7 1 [0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 4 6 1 [0,0,0,-1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,3,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 8 24 1 [-1,-4,-9,8,0],.p 6 24 1 [-1,-4,-9,8,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 4 6 1 [0,0,0,-1,0],
.p 9 27 1 [-1,-4,-9,8,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 6 5 0 [0,-1,-2,1,0],.p 7 4 0 [0,-1,-2,1,0,0],.d 3 7 2 [0,-1,0,1,0],
.p 9 3 0 [0,-1,1,0,0],.p 9 26 1 [-1,-7,11,6,0],.d 0 1 1 [-1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 3 12 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 3 5 2 [0,-1,1,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 5 11 1 [0,0,-1,0,0],.d 3 12 1 [0,-1,0,0,0],
.d 3 7 2 [0,-1,1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.d 1 9 1 [0,0,-1,0,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.p 6 5 0 [0,-1,-3,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 11 26 1 [-1,-7,11,6,0],.p 11 3 0 [0,-1,1,0,0],.d 2 7 1 [0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 4 6 1 [0,0,0,-1,0],
.p 9 4 0 [0,-1,-2,1,0,0],.d 1 3 2 [0,0,0,-1,1,0],.p 8 5 0 [0,-1,-2,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 6 27 1 [-1,-4,-9,8,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 4 11 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 2 [-2,2,2,3,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 3 6 1 [0,0,0,0,-1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.p 8 24 1 [-1,-4,-9,8,0],.p 6 24 1 [-1,-4,-9,8,0],
.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 4 6 1 [0,0,0,-1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 4 7 1 [0,0,0,-1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 9 13 1 [0,-1,0,0,0],.d 0 3 1 [-1,1,1,1,0],
.d 5 11 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,1,0],.p 8 5 0 [0,-1,-3,1,0],
.d 0 3 1 [-1,1,1,1,0],.d 0 1 1 [-1,1,1,1,0],.d 3 11 1 [0,0,-1,0,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 1 6 1 [0,0,0,0,-1,0],
.d 8 9 1 [0,0,-1,0,0,0],.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 8 3 0 [0,0,-1,1,0],
.d 11 12 1 [0,-1,0,0,0],.d 0 1 1 [-1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],
.d 4 6 1 [0,0,0,-1,0],.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,0],.d 4 7 1 [0,0,0,-1,0],
.d 1 4 1 [0,0,0,0,-1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.p 8 24 1 [-1,-4,-9,8,0],
.p 9 27 1 [-1,-4,-9,8,0],.d 0 1 1 [-1,1,1,1,1,0],.p 11 3 0 [0,-1,1,0,0],
.d 3 9 1 [0,0,-1,0,0],.d 0 1 1 [-1,1,1,1,0],.d 1 4 1 [0,0,0,0,-1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 11 26 1 [-1,-7,11,6,0],.d 0 3 1 [-1,1,1,1,0],.d 4 7 1 [0,0,0,-1,0],
.p 9 26 2 [-2,-5,-12,8,5,0],.p 9 4 0 [0,-1,-2,1,0,0],.p 8 5 0 [0,-1,-2,1,0],
.d 0 1 1 [-1,1,1,1,1,0],.d 0 3 1 [-1,1,1,1,1,0],.d 0 1 1 [-1,1,1,1,1,0],
.p 8 24 1 [-1,-4,-9,8,0],.d 0 1 1 [-1,1,1,1,1,0],.p 8 5 0 [0,-1,-3,1,0],
.d 0 1 1 [-1,1,1,1,0]]



theorem test_2_10 :
    checkN 2 [] = true ∧ checkN 3 [] = true ∧ checkN 4 [] = true ∧ checkN 5 [] = true ∧
    checkN 6 wit6 = true ∧ checkN 7 [] = true ∧ checkN 8 wit8 = true ∧
    checkN 9 wit9 = true ∧ checkN 10 wit10 = true := by decide

set_option maxHeartbeats 1000000 in
theorem test_11 : checkN 11 wit11 = true := by decide

set_option maxHeartbeats 2000000 in
theorem test_12 : checkN 12 wit12 = true := by decide

set_option maxHeartbeats 5000000 in
theorem test_13 : checkN 13 wit13 = true := by decide

set_option maxHeartbeats 15000000 in
theorem test_14 : checkN 14 wit14 = true := by decide

end OMA.P_oeis_a290653_Main

theorem OMA.solution : type_of% @OMA.S_oeis_a290653.main := by
  refine ⟨⟨by decide, OMA.P_oeis_a290653_Part1.perfect_fifteen⟩, ?_⟩
  rintro n ⟨hn2, hperf⟩
  by_contra hlt
  have hle14 : n ≤ 14 := by omega
  have h := OMA.P_oeis_a290653_Main.test_2_10
  interval_cases n
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) [] h.1 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) [] h.2.1 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) [] h.2.2.1 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) [] h.2.2.2.1 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) _ h.2.2.2.2.1 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) [] h.2.2.2.2.2.1 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) _ h.2.2.2.2.2.2.1 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) _ h.2.2.2.2.2.2.2.1 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) _ h.2.2.2.2.2.2.2.2 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) _ OMA.P_oeis_a290653_Main.test_11 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) _ OMA.P_oeis_a290653_Main.test_12 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) _ OMA.P_oeis_a290653_Main.test_13 hperf
  · exact OMA.P_oeis_a290653_Main.no_perfect_of_checkN (by omega) _ OMA.P_oeis_a290653_Main.test_14 hperf
