import OMAReductions.R_opg_negative_association_in_uniform_forests_R1_H2_R1

open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

namespace OMA.Proof_uniform_forests_H2

private lemma isCycle_cons_of_isPath {V : Type*} {G : SimpleGraph V} {u v : V}
    (hvu : G.Adj v u) {p : G.Walk u v} (hp : p.IsPath) (hnot : s(v, u) ∉ p.edges) :
    (Walk.cons hvu p).IsCycle := by
  refine ⟨⟨?_, by intro h; cases h⟩, ?_⟩
  · rw [Walk.isTrail_def, Walk.edges_cons, List.nodup_cons]
    exact ⟨hnot, hp.isTrail.edges_nodup⟩
  · simpa [Walk.support_cons] using hp.support_nodup

private lemma split_walk_at_edge {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) {e : Sym2 V}, e ∈ w.edges →
      ∃ (x y : V) (w₁ : G.Walk a x) (h : G.Adj x y) (w₂ : G.Walk y b),
        s(x, y) = e ∧ w = w₁.append (Walk.cons h w₂)
  | _, _, Walk.nil, _, he => by simp at he
  | a, b, Walk.cons (v := c) hac w', e, he => by
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨a, c, Walk.nil, hac, w', rfl, rfl⟩
    · obtain ⟨x, y, w₁, hxy, w₂, hse, hw'⟩ := split_walk_at_edge w' he'
      refine ⟨x, y, Walk.cons hac w₁, hxy, w₂, hse, ?_⟩
      rw [hw', Walk.cons_append]

private lemma support_append_cons {V : Type*} {G : SimpleGraph V} {a x y b : V}
    (w₁ : G.Walk a x) (h : G.Adj x y) (w₂ : G.Walk y b) :
    (w₁.append (Walk.cons h w₂)).support = w₁.support ++ w₂.support := by
  rw [Walk.support_append, Walk.support_cons, List.tail_cons]

private lemma exists_path_of_isCycle_mem_edges {V : Type*} {G : SimpleGraph V}
    {w u v : V} {c : G.Walk w w} (hc : c.IsCycle) {e : Sym2 V}
    (hx : s(u, v) ∈ c.edges) (he : e ∈ c.edges) (hex : e ≠ s(u, v)) :
    ∃ p : G.Walk u v, p.IsPath ∧ s(u, v) ∉ p.edges ∧ e ∈ p.edges := by
  obtain ⟨x, y, w₁, hxy, w₂, hse, hceq⟩ := split_walk_at_edge c hx
  have hsup_eq : c.support = w₁.support ++ w₂.support := by
    rw [hceq, support_append_cons]
  have htail_eq : c.support.tail = w₁.support.tail ++ w₂.support := by
    rw [hsup_eq]
    cases hw1 : w₁.support with
    | nil => exact absurd hw1 (Walk.support_ne_nil w₁)
    | cons a l => simp
  have hnodup_rot : (w₂.support ++ w₁.support.tail).Nodup := by
    have hnd := hc.support_nodup
    rw [htail_eq, List.nodup_append] at hnd
    rw [List.nodup_append]
    exact ⟨hnd.2.1, hnd.1, fun a ha b hb => Ne.symm (hnd.2.2 b hb a ha)⟩
  let q : G.Walk y x := w₂.append w₁
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, Walk.support_append]
    exact hnodup_rot
  have hcedges : c.edges = w₁.edges ++ s(x, y) :: w₂.edges := by
    rw [hceq, Walk.edges_append, Walk.edges_cons]
  have hnd_edges := hc.edges_nodup
  rw [hcedges, List.nodup_append] at hnd_edges
  have hnot_q : s(x, y) ∉ q.edges := by
    rw [Walk.edges_append, List.mem_append]
    rintro (h2 | h1)
    · exact (List.nodup_cons.mp hnd_edges.2.1).1 h2
    · exact hnd_edges.2.2 s(x, y) h1 s(x, y) (List.mem_cons_self ..) rfl
  have he_q : e ∈ q.edges := by
    rw [hcedges, List.mem_append, List.mem_cons] at he
    rw [Walk.edges_append, List.mem_append]
    rcases he with h1 | hEq | h2
    · exact Or.inr h1
    · exact absurd (hEq.trans hse) hex
    · exact Or.inl h2
  rcases Sym2.eq_iff.mp hse with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨q.reverse, hq_path.reverse, ?_, ?_⟩
    · rw [Walk.edges_reverse, List.mem_reverse]
      exact hnot_q
    · rw [Walk.edges_reverse, List.mem_reverse]
      exact he_q
  · refine ⟨q, hq_path, ?_, he_q⟩
    simpa [Sym2.eq_swap] using hnot_q

private lemma split_walk_at_vertex {V : Type*} {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b) {z : V}, z ∈ w.support →
      ∃ (w₁ : G.Walk a z) (w₂ : G.Walk z b), w = w₁.append w₂
  | a, _, Walk.nil, z, hz => by
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    exact ⟨Walk.nil, Walk.nil, rfl⟩
  | a, b, Walk.cons h w', z, hz => by
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact ⟨Walk.nil, Walk.cons h w', rfl⟩
    · obtain ⟨w₁, w₂, hw'⟩ := split_walk_at_vertex w' hz'
      exact ⟨Walk.cons h w₁, w₂, by rw [hw', Walk.cons_append]⟩

private lemma split_at_first_mem {V : Type*} {G : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (w : G.Walk a b), b ∈ S →
      ∃ (z : V) (w₁ : G.Walk a z) (w₂ : G.Walk z b),
        w = w₁.append w₂ ∧ z ∈ S ∧ ∀ v ∈ w₁.support, v ∈ S → v = z
  | a, _, Walk.nil, ha => ⟨a, Walk.nil, Walk.nil, rfl, ha, fun v hv _ => by simpa using hv⟩
  | a, b, Walk.cons h w', hb => by
    by_cases ha : a ∈ S
    · exact ⟨a, Walk.nil, Walk.cons h w', rfl, ha, fun v hv _ => by simpa using hv⟩
    · obtain ⟨z, w₁, w₂, hw', hz, hfirst⟩ := split_at_first_mem S w' hb
      refine ⟨z, Walk.cons h w₁, w₂, by rw [hw', Walk.cons_append], hz, ?_⟩
      intro v hv hvS
      rw [Walk.support_cons, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact absurd hvS ha
      · exact hfirst v hv' hvS

private lemma split_at_last_mem {V : Type*} {G : SimpleGraph V} (S : Set V)
    {a b : V} (w : G.Walk a b) (ha : a ∈ S) :
    ∃ (z : V) (w₁ : G.Walk a z) (w₂ : G.Walk z b),
      w = w₁.append w₂ ∧ z ∈ S ∧ ∀ v ∈ w₂.support, v ∈ S → v = z := by
  obtain ⟨z, r₁, r₂, hrev, hz, hfirst⟩ := split_at_first_mem S w.reverse ha
  refine ⟨z, r₂.reverse, r₁.reverse, ?_, hz, ?_⟩
  · have h := congrArg Walk.reverse hrev
    rw [Walk.reverse_reverse, Walk.reverse_append] at h
    exact h
  · intro v hv hvS
    rw [Walk.support_reverse, List.mem_reverse] at hv
    exact hfirst v hv hvS

private lemma path_of_append_left {V : Type*} {G : SimpleGraph V} {a b c : V}
    {w₁ : G.Walk a b} {w₂ : G.Walk b c} (h : (w₁.append w₂).IsPath) : w₁.IsPath := by
  rw [Walk.isPath_def] at h ⊢
  rw [Walk.support_append, List.nodup_append] at h
  exact h.1

private lemma path_of_append_right {V : Type*} {G : SimpleGraph V} {a b c : V}
    {w₁ : G.Walk a b} {w₂ : G.Walk b c} (h : (w₁.append w₂).IsPath) : w₂.IsPath := by
  have hrev : (w₂.reverse.append w₁.reverse).IsPath := by
    rw [← Walk.reverse_append]
    exact h.reverse
  simpa using (path_of_append_left hrev).reverse

private lemma isPath_append_of_inter_eq {V : Type*} {G : SimpleGraph V} {a b c : V}
    {w₁ : G.Walk a b} {w₂ : G.Walk b c} (h₁ : w₁.IsPath) (h₂ : w₂.IsPath)
    (hinter : ∀ v, v ∈ w₁.support → v ∈ w₂.support → v = b) :
    (w₁.append w₂).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨h₁.support_nodup, h₂.support_nodup.tail, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hx2 : x ∈ w₂.support := List.mem_of_mem_tail hy
  have hxb : x = b := hinter x hx hx2
  subst hxb
  have hhead : w₂.support = x :: w₂.support.tail := by
    cases hws : w₂.support with
    | nil => exact absurd hws (Walk.support_ne_nil w₂)
    | cons u l =>
      have hu : u = x := by
        have := Walk.head_support w₂
        simpa [hws] using this
      subst hu
      rfl
  have hnd := h₂.support_nodup
  rw [hhead, List.nodup_cons] at hnd
  exact hnd.1 hy

private lemma mem_support_of_append_disjoint {V : Type*} {G : SimpleGraph V} {a b c : V}
    {w₁ : G.Walk a b} {w₂ : G.Walk b c} (h : (w₁.append w₂).IsPath)
    {v : V} (hv1 : v ∈ w₁.support) (hv2 : v ∈ w₂.support) : v = b := by
  by_contra hne
  have hhead : w₂.support = b :: w₂.support.tail := by
    cases hws : w₂.support with
    | nil => exact absurd hws (Walk.support_ne_nil w₂)
    | cons u l =>
      have hu : u = b := by
        have := Walk.head_support w₂
        simpa [hws] using this
      subst hu
      rfl
  rw [hhead, List.mem_cons] at hv2
  have hv2t : v ∈ w₂.support.tail := hv2.resolve_left hne
  have hnd := h.support_nodup
  rw [Walk.support_append, List.nodup_append] at hnd
  exact hnd.2.2 v hv1 v hv2t rfl

private lemma path_loop_nil {V : Type*} {G : SimpleGraph V} {u : V} {p : G.Walk u u}
    (hp : p.IsPath) : p = Walk.nil := by
  cases p with
  | nil => rfl
  | cons h p' =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    exact absurd (Walk.end_mem_support p') hnd.1

private lemma cycle_of_two_paths {V : Type*} {G : SimpleGraph V} {z₁ z₂ : V}
    {p₁ p₂ : G.Walk z₁ z₂} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hinter : ∀ v, v ∈ p₁.support → v ∈ p₂.support → v = z₁ ∨ v = z₂)
    {e y : Sym2 V} (he : e ∈ p₁.edges) (hy : y ∈ p₂.edges) (hey : e ≠ y) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ e ∈ c.edges ∧ y ∈ c.edges := by
  cases p₁ with
  | nil => simp at he
  | @cons _ w _ hzw p₁' =>
    have hp₁'_path : p₁'.IsPath := by
      have hnd := hp₁.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      rw [Walk.isPath_def]
      exact hnd.2
    have hz₁_not_p₁' : z₁ ∉ p₁'.support := by
      have hnd := hp₁.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hcomb_path : (p₁'.append p₂.reverse).IsPath := by
      refine isPath_append_of_inter_eq hp₁'_path hp₂.reverse ?_
      intro v hv1 hv2
      rw [Walk.support_reverse, List.mem_reverse] at hv2
      have hv1full : v ∈ (Walk.cons hzw p₁').support := by
        rw [Walk.support_cons]
        exact List.mem_cons_of_mem z₁ hv1
      rcases hinter v hv1full hv2 with rfl | rfl
      · exact absurd hv1 hz₁_not_p₁'
      · rfl
    have hnot_edge : s(z₁, w) ∉ (p₁'.append p₂.reverse).edges := by
      rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse]
      rintro (h1 | h2)
      · have hnd := hp₁.isTrail.edges_nodup
        rw [Walk.edges_cons, List.nodup_cons] at hnd
        exact hnd.1 h1
      · have hw_p2 : w ∈ p₂.support := Walk.snd_mem_support_of_mem_edges p₂ h2
        have hw_p1 : w ∈ (Walk.cons hzw p₁').support := by
          rw [Walk.support_cons]
          exact List.mem_cons_of_mem z₁ (Walk.start_mem_support p₁')
        rcases hinter w hw_p1 hw_p2 with hw1 | hw2
        · exact G.ne_of_adj hzw hw1.symm
        · subst hw2
          have hp1_nil : p₁' = Walk.nil := path_loop_nil hp₁'_path
          subst hp1_nil
          obtain ⟨a, b, r₁, hab, r₂, hse, hp2eq⟩ := split_walk_at_edge p₂ h2
          have he_eq : e = s(z₁, w) := by simpa using he
          rcases Sym2.eq_iff.mp hse.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · have hr1_path : r₁.IsPath := path_of_append_left (hp2eq ▸ hp₂)
            have hr2_path : r₂.IsPath := by
              have hnd := (path_of_append_right (hp2eq ▸ hp₂)).support_nodup
              rw [Walk.support_cons, List.nodup_cons] at hnd
              rw [Walk.isPath_def]
              exact hnd.2
            have hr1_nil : r₁ = Walk.nil := path_loop_nil hr1_path
            have hr2_nil : r₂ = Walk.nil := path_loop_nil hr2_path
            rw [hp2eq, hr1_nil, hr2_nil] at hy
            simp only [Walk.nil_append, Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at hy
            exact hey (he_eq.trans hy.symm)
          · have hnd := hp₂.support_nodup
            rw [hp2eq, support_append_cons, List.nodup_append] at hnd
            exact hnd.2.2 z₁ (Walk.start_mem_support r₁) z₁ (Walk.start_mem_support r₂) rfl
    refine ⟨z₁, Walk.cons hzw (p₁'.append p₂.reverse),
      isCycle_cons_of_isPath hzw hcomb_path hnot_edge, ?_, ?_⟩
    · rw [Walk.edges_cons, Walk.edges_append, List.mem_cons, List.mem_append]
      rw [Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl he')
    · rw [Walk.edges_cons, Walk.edges_append, Walk.edges_reverse, List.mem_cons, List.mem_append,
        List.mem_reverse]
      exact Or.inr (Or.inr hy)

private lemma sameCycle_trans {V : Type*} {G : SimpleGraph V} {e x y : Sym2 V}
    (hex : e ≠ x) (hxy : x ≠ y) (hey : e ≠ y)
    (h1 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ e ∈ c.edges ∧ x ∈ c.edges)
    (h2 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ x ∈ c.edges ∧ y ∈ c.edges) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ e ∈ c.edges ∧ y ∈ c.edges := by
  rcases x with ⟨u, v⟩
  obtain ⟨v1, c1, hc1, he1, hx1⟩ := h1
  obtain ⟨v2, c2, hc2, hx2, hy2⟩ := h2
  have huv : G.Adj u v := by
    have hm : s(u, v) ∈ G.edgeSet := c1.edges_subset_edgeSet hx1
    simpa using hm
  obtain ⟨P, hP_path, hx_not_P, he_P⟩ := exists_path_of_isCycle_mem_edges hc1 hx1 he1 hex
  obtain ⟨Q, hQ_path, hx_not_Q, hy_Q⟩ := exists_path_of_isCycle_mem_edges hc2 hx2 hy2 hxy.symm
  obtain ⟨a, b, Q₁, hab, Q₂, hsy, hQeq⟩ := split_walk_at_edge Q hy_Q
  have hQ_sup : Q.support = Q₁.support ++ Q₂.support := by
    rw [hQeq, support_append_cons]
  have hQ_nd : (Q₁.support ++ Q₂.support).Nodup := hQ_sup ▸ hQ_path.support_nodup
  have hQ12_disj : ∀ z, z ∈ Q₁.support → z ∈ Q₂.support → False := fun z h1 h2 =>
    (List.nodup_append.mp hQ_nd).2.2 z h1 z h2 rfl
  let S : Set V := {z | z ∈ P.support}
  have huS : u ∈ S := Walk.start_mem_support P
  have hvS : v ∈ S := Walk.end_mem_support P
  obtain ⟨w₁, Q₁a, R₁, hQ₁eq, hw₁S, hw₁_last⟩ := split_at_last_mem S Q₁ huS
  obtain ⟨w₂, R₂, Q₂b, hQ₂eq, hw₂S, hw₂_first⟩ := split_at_first_mem S Q₂ hvS
  let R : G.Walk w₁ w₂ := R₁.append (Walk.cons hab R₂)
  have hR_sub_Q : Q = Q₁a.append (R.append Q₂b) := by
    calc Q = Q₁.append (Walk.cons hab Q₂) := hQeq
      _ = (Q₁a.append R₁).append (Walk.cons hab (R₂.append Q₂b)) := by rw [hQ₁eq, hQ₂eq]
      _ = Q₁a.append (R₁.append (Walk.cons hab (R₂.append Q₂b))) := (Walk.append_assoc ..).symm
      _ = Q₁a.append (R₁.append ((Walk.cons hab R₂).append Q₂b)) := by rw [Walk.cons_append]
      _ = Q₁a.append ((R₁.append (Walk.cons hab R₂)).append Q₂b) :=
            congrArg (Q₁a.append) (Walk.append_assoc R₁ (Walk.cons hab R₂) Q₂b)
  have hR_path : R.IsPath :=
    path_of_append_left (path_of_append_right (hR_sub_Q ▸ hQ_path))
  have hy_R : y ∈ R.edges := by
    rw [Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
    exact Or.inr (Or.inl hsy.symm)
  have hx_not_R : s(u, v) ∉ R.edges := by
    intro hmem
    apply hx_not_Q
    rw [hR_sub_Q, Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append]
    exact Or.inr (Or.inl hmem)
  have hw₁_ne_w₂ : w₁ ≠ w₂ := by
    intro heq
    have h1m : w₁ ∈ Q₁.support := by
      rw [hQ₁eq, Walk.support_append, List.mem_append]
      exact Or.inl (Walk.end_mem_support Q₁a)
    have h2m : w₂ ∈ Q₂.support := by
      rw [hQ₂eq, Walk.support_append, List.mem_append]
      exact Or.inl (Walk.end_mem_support R₂)
    exact hQ12_disj w₁ h1m (heq ▸ h2m)
  have hR_inter_P : ∀ z, z ∈ R.support → z ∈ P.support → z = w₁ ∨ z = w₂ := by
    intro z hzR hzP
    rw [support_append_cons, List.mem_append] at hzR
    rcases hzR with hz1 | hz2
    · exact Or.inl (hw₁_last z hz1 hzP)
    · exact Or.inr (hw₂_first z hz2 hzP)
  have finish : ∀ (z₁ z₂ : V) (Pl : G.Walk u z₁) (Pm : G.Walk z₁ z₂) (Pr : G.Walk z₂ v)
      (R' : G.Walk z₁ z₂),
      P = Pl.append (Pm.append Pr) →
      R'.IsPath →
      y ∈ R'.edges →
      s(u, v) ∉ R'.edges →
      (∀ z, z ∈ R'.support → z ∈ P.support → z = z₁ ∨ z = z₂) →
      ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ e ∈ c.edges ∧ y ∈ c.edges := by
    intro z₁ z₂ Pl Pm Pr R' hPeq hR'_path hy_R' hx_not_R' hR'_inter
    have hP_edges : P.edges = Pl.edges ++ (Pm.edges ++ Pr.edges) := by
      rw [hPeq, Walk.edges_append, Walk.edges_append]
    rw [hP_edges, List.mem_append, List.mem_append] at he_P
    have hPm_path : Pm.IsPath := path_of_append_left (path_of_append_right (hPeq ▸ hP_path))
    have hPl_path : Pl.IsPath := path_of_append_left (hPeq ▸ hP_path)
    have hPr_path : Pr.IsPath := path_of_append_right (path_of_append_right (hPeq ▸ hP_path))
    have hPm_sub : ∀ z, z ∈ Pm.support → z ∈ P.support := by
      intro z hz
      rw [hPeq, Walk.support_append, List.mem_append]
      by_cases h1 : z = z₁
      · subst h1; exact Or.inl (Walk.end_mem_support Pl)
      · refine Or.inr ?_
        have hhead : (Pm.append Pr).support = z₁ :: (Pm.append Pr).support.tail := by
          cases hws : (Pm.append Pr).support with
          | nil => exact absurd hws (Walk.support_ne_nil _)
          | cons a l =>
            have ha : a = z₁ := by simpa [hws] using Walk.head_support (Pm.append Pr)
            subst ha; rfl
        have hmem : z ∈ (Pm.append Pr).support := by
          rw [Walk.support_append, List.mem_append]
          exact Or.inl hz
        rw [hhead, List.mem_cons] at hmem
        exact hmem.resolve_left h1
    have hPl_sub : ∀ z, z ∈ Pl.support → z ∈ P.support := by
      intro z hz
      rw [hPeq, Walk.support_append, List.mem_append]
      exact Or.inl hz
    have hPr_sub : ∀ z, z ∈ Pr.support → z ∈ P.support := by
      intro z hz
      rw [hPeq, Walk.support_append, List.mem_append]
      by_cases h1 : z = z₁
      · subst h1; exact Or.inl (Walk.end_mem_support Pl)
      · refine Or.inr ?_
        have hhead : (Pm.append Pr).support = z₁ :: (Pm.append Pr).support.tail := by
          cases hws : (Pm.append Pr).support with
          | nil => exact absurd hws (Walk.support_ne_nil _)
          | cons a l =>
            have ha : a = z₁ := by simpa [hws] using Walk.head_support (Pm.append Pr)
            subst ha; rfl
        have hmem : z ∈ (Pm.append Pr).support := by
          rw [Walk.support_append, List.mem_append]
          by_cases h2 : z = z₂
          · subst h2; exact Or.inl (Walk.end_mem_support Pm)
          · refine Or.inr ?_
            have hhead2 : Pr.support = z₂ :: Pr.support.tail := by
              cases hws : Pr.support with
              | nil => exact absurd hws (Walk.support_ne_nil _)
              | cons a l =>
                have ha : a = z₂ := by simpa [hws] using Walk.head_support Pr
                subst ha; rfl
            rw [hhead2, List.mem_cons] at hz
            exact hz.resolve_left h2
        rw [hhead, List.mem_cons] at hmem
        exact hmem.resolve_left h1
    rcases he_P with he_l | he_m | he_r
    · -- Case e ∈ Pl.edges: close Pl ++ R' ++ Pr with edge (v, u)
      have hz₁_ne_z₂ : z₁ ≠ z₂ := by
        intro h
        subst h
        have hnd := hR'_path.support_nodup
        cases R' with
        | nil => simp at hy_R'
        | cons h' r' =>
          have hhead := Walk.head_support (Walk.cons h' r')
          have hlast := Walk.getLast_support (Walk.cons h' r')
          have hlen : 2 ≤ (Walk.cons h' r').support.length := by simp [Walk.length_support]
          cases hw : (Walk.cons h' r').support with
          | nil => exact absurd hw (Walk.support_ne_nil _)
          | cons a l =>
            rw [hw, List.nodup_cons] at hnd
            have ha : a = z₁ := by simpa [hw] using hhead
            have hget : (Walk.cons h' r').support.getLast (Walk.support_ne_nil _) ∈ l := by
              cases l with
              | nil => simp [hw] at hlen
              | cons x xs => simp [hw]
            rw [hlast] at hget
            rw [ha] at hnd
            exact hnd.1 hget
      have hPl_Pr_disj : ∀ z, z ∈ Pl.support → z ∈ Pr.support → False := by
        intro z hzl hzr
        have h1 := mem_support_of_append_disjoint (hPeq ▸ hP_path) hzl
          (by
            rw [Walk.support_append, List.mem_append]
            by_cases h2 : z = z₂
            · subst h2; exact Or.inl (Walk.end_mem_support Pm)
            · refine Or.inr ?_
              have hhead2 : Pr.support = z₂ :: Pr.support.tail := by
                cases hws : Pr.support with
                | nil => exact absurd hws (Walk.support_ne_nil _)
                | cons a l =>
                  have ha : a = z₂ := by simpa [hws] using Walk.head_support Pr
                  subst ha; rfl
              rw [hhead2, List.mem_cons] at hzr
              exact hzr.resolve_left h2)
        subst h1
        have h2 := mem_support_of_append_disjoint (path_of_append_right (hPeq ▸ hP_path))
          (Walk.start_mem_support Pm) hzr
        exact hz₁_ne_z₂ h2
      have hRPr_path : (R'.append Pr).IsPath := by
        refine isPath_append_of_inter_eq hR'_path hPr_path ?_
        intro z hzR hzPr
        rcases hR'_inter z hzR (hPr_sub z hzPr) with rfl | rfl
        · exact False.elim (hPl_Pr_disj z (Walk.end_mem_support Pl) hzPr)
        · rfl
      have hfull_path : (Pl.append (R'.append Pr)).IsPath := by
        refine isPath_append_of_inter_eq hPl_path hRPr_path ?_
        intro z hzPl hzRPr
        rw [Walk.support_append, List.mem_append] at hzRPr
        rcases hzRPr with hzR | hzPrt
        · rcases hR'_inter z hzR (hPl_sub z hzPl) with rfl | rfl
          · rfl
          · exact False.elim (hPl_Pr_disj z hzPl (Walk.start_mem_support Pr))
        · exact False.elim (hPl_Pr_disj z hzPl (List.mem_of_mem_tail hzPrt))
      have hnot_x : s(v, u) ∉ (Pl.append (R'.append Pr)).edges := by
        rw [Sym2.eq_swap, Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append]
        rintro (hl | hr' | hr)
        · exact hx_not_P (by rw [hP_edges, List.mem_append]; exact Or.inl hl)
        · exact hx_not_R' hr'
        · exact hx_not_P (by rw [hP_edges, List.mem_append, List.mem_append]; exact Or.inr (Or.inr hr))
      refine ⟨v, Walk.cons huv.symm (Pl.append (R'.append Pr)),
        isCycle_cons_of_isPath huv.symm hfull_path hnot_x, ?_, ?_⟩
      · rw [Walk.edges_cons, Walk.edges_append, Walk.edges_append]
        simp [he_l]
      · rw [Walk.edges_cons, Walk.edges_append, Walk.edges_append]
        simp [hy_R']
    · -- Case e ∈ Pm.edges: combine Pm and R'
      exact cycle_of_two_paths hPm_path hR'_path
        (fun z hz1 hz2 => hR'_inter z hz2 (hPm_sub z hz1)) he_m hy_R' hey
    · -- Case e ∈ Pr.edges: same cycle Pl ++ R' ++ Pr + (v, u)
      have hz₁_ne_z₂ : z₁ ≠ z₂ := by
        intro h
        subst h
        have hnd := hR'_path.support_nodup
        cases R' with
        | nil => simp at hy_R'
        | cons h' r' =>
          have hhead := Walk.head_support (Walk.cons h' r')
          have hlast := Walk.getLast_support (Walk.cons h' r')
          have hlen : 2 ≤ (Walk.cons h' r').support.length := by simp [Walk.length_support]
          cases hw : (Walk.cons h' r').support with
          | nil => exact absurd hw (Walk.support_ne_nil _)
          | cons a l =>
            rw [hw, List.nodup_cons] at hnd
            have ha : a = z₁ := by simpa [hw] using hhead
            have hget : (Walk.cons h' r').support.getLast (Walk.support_ne_nil _) ∈ l := by
              cases l with
              | nil => simp [hw] at hlen
              | cons x xs => simp [hw]
            rw [hlast] at hget
            rw [ha] at hnd
            exact hnd.1 hget
      have hPl_Pr_disj : ∀ z, z ∈ Pl.support → z ∈ Pr.support → False := by
        intro z hzl hzr
        have h1 := mem_support_of_append_disjoint (hPeq ▸ hP_path) hzl
          (by
            rw [Walk.support_append, List.mem_append]
            by_cases h2 : z = z₂
            · subst h2; exact Or.inl (Walk.end_mem_support Pm)
            · refine Or.inr ?_
              have hhead2 : Pr.support = z₂ :: Pr.support.tail := by
                cases hws : Pr.support with
                | nil => exact absurd hws (Walk.support_ne_nil _)
                | cons a l =>
                  have ha : a = z₂ := by simpa [hws] using Walk.head_support Pr
                  subst ha; rfl
              rw [hhead2, List.mem_cons] at hzr
              exact hzr.resolve_left h2)
        subst h1
        have h2 := mem_support_of_append_disjoint (path_of_append_right (hPeq ▸ hP_path))
          (Walk.start_mem_support Pm) hzr
        exact hz₁_ne_z₂ h2
      have hRPr_path : (R'.append Pr).IsPath := by
        refine isPath_append_of_inter_eq hR'_path hPr_path ?_
        intro z hzR hzPr
        rcases hR'_inter z hzR (hPr_sub z hzPr) with rfl | rfl
        · exact False.elim (hPl_Pr_disj z (Walk.end_mem_support Pl) hzPr)
        · rfl
      have hfull_path : (Pl.append (R'.append Pr)).IsPath := by
        refine isPath_append_of_inter_eq hPl_path hRPr_path ?_
        intro z hzPl hzRPr
        rw [Walk.support_append, List.mem_append] at hzRPr
        rcases hzRPr with hzR | hzPrt
        · rcases hR'_inter z hzR (hPl_sub z hzPl) with rfl | rfl
          · rfl
          · exact False.elim (hPl_Pr_disj z hzPl (Walk.start_mem_support Pr))
        · exact False.elim (hPl_Pr_disj z hzPl (List.mem_of_mem_tail hzPrt))
      have hnot_x : s(v, u) ∉ (Pl.append (R'.append Pr)).edges := by
        rw [Sym2.eq_swap, Walk.edges_append, Walk.edges_append, List.mem_append, List.mem_append]
        rintro (hl | hr' | hr)
        · exact hx_not_P (by rw [hP_edges, List.mem_append]; exact Or.inl hl)
        · exact hx_not_R' hr'
        · exact hx_not_P (by rw [hP_edges, List.mem_append, List.mem_append]; exact Or.inr (Or.inr hr))
      refine ⟨v, Walk.cons huv.symm (Pl.append (R'.append Pr)),
        isCycle_cons_of_isPath huv.symm hfull_path hnot_x, ?_, ?_⟩
      · rw [Walk.edges_cons, Walk.edges_append, Walk.edges_append]
        simp [he_r]
      · rw [Walk.edges_cons, Walk.edges_append, Walk.edges_append]
        simp [hy_R']
  obtain ⟨Pa, Pb, hPab⟩ := split_walk_at_vertex P hw₁S
  have hw₂_ab : w₂ ∈ Pa.support ∨ w₂ ∈ Pb.support := by
    have hm : w₂ ∈ (Pa.append Pb).support := hPab ▸ hw₂S
    rw [Walk.support_append, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hw₂_ab with hw₂a | hw₂b
  · obtain ⟨Pl, Pm, hPaeq⟩ := split_walk_at_vertex Pa hw₂a
    refine finish w₂ w₁ Pl Pm Pb R.reverse ?_ hR_path.reverse
      (by rw [Walk.edges_reverse, List.mem_reverse]; exact hy_R)
      (by rw [Walk.edges_reverse, List.mem_reverse]; exact hx_not_R) ?_
    · rw [hPab, hPaeq, Walk.append_assoc]
    · intro z hzR hzP
      rw [Walk.support_reverse, List.mem_reverse] at hzR
      exact (hR_inter_P z hzR hzP).symm
  · obtain ⟨Pm, Pr, hPbeq⟩ := split_walk_at_vertex Pb hw₂b
    exact finish w₁ w₂ Pa Pm Pr R (by rw [hPab, hPbeq]) hR_path hy_R hx_not_R hR_inter_P

private lemma forest_factor {V : Type} [Fintype V] (G : SimpleGraph V)
    (E₁ E₂ : Set (Sym2 V))
    (hE₁ : E₁ ⊆ G.edgeSet) (hE₂ : E₂ ⊆ G.edgeSet)
    (hdisj : Disjoint E₁ E₂) (hun : E₁ ∪ E₂ = G.edgeSet)
    (hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      (∀ z ∈ c.edges, z ∈ E₁) ∨ (∀ z ∈ c.edges, z ∈ E₂))
    (S₁ S₂ : Set (Sym2 V)) (hS₁ : S₁ ⊆ E₁) (hS₂ : S₂ ⊆ E₂) :
    numForests G (S₁ ∪ S₂) =
      {F : Set (Sym2 V) | F ⊆ E₁ ∧ (fromEdgeSet F).IsAcyclic ∧ S₁ ⊆ F}.ncard *
      {F : Set (Sym2 V) | F ⊆ E₂ ∧ (fromEdgeSet F).IsAcyclic ∧ S₂ ⊆ F}.ncard := by
  let A : Set (Set (Sym2 V)) := {F | F ⊆ E₁ ∧ (fromEdgeSet F).IsAcyclic ∧ S₁ ⊆ F}
  let B : Set (Set (Sym2 V)) := {F | F ⊆ E₂ ∧ (fromEdgeSet F).IsAcyclic ∧ S₂ ⊆ F}
  let C : Set (Set (Sym2 V)) := {F | F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic ∧ S₁ ∪ S₂ ⊆ F}
  have hbij : Set.BijOn (fun p : Set (Sym2 V) × Set (Sym2 V) => p.1 ∪ p.2) (A ×ˢ B) C := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨F₁, F₂⟩ ⟨⟨hF₁E, hF₁a, hS₁F⟩, ⟨hF₂E, hF₂a, hS₂F⟩⟩
      refine ⟨?_, ?_, Set.union_subset_union hS₁F hS₂F⟩
      · exact Set.union_subset (hF₁E.trans hE₁) (hF₂E.trans hE₂)
      · intro v c hc
        have hcG_edges : ∀ z ∈ c.edges, z ∈ G.edgeSet := by
          intro z hz
          have hm := c.edges_subset_edgeSet hz
          rw [edgeSet_fromEdgeSet] at hm
          exact (Set.union_subset (hF₁E.trans hE₁) (hF₂E.trans hE₂)) hm.1
        let cG : G.Walk v v := c.transfer G (fun z hz => hcG_edges z hz)
        have hcG : cG.IsCycle := hc.transfer _
        have hce : cG.edges = c.edges := Walk.edges_transfer c _
        rcases hcyc v cG hcG with hall1 | hall2
        · apply hF₁a (c.transfer (fromEdgeSet F₁) ?_) (hc.transfer _)
          intro z hz
          have hm := c.edges_subset_edgeSet hz
          rw [edgeSet_fromEdgeSet] at hm ⊢
          refine ⟨?_, hm.2⟩
          have hz1 : z ∈ E₁ := hall1 z (hce ▸ hz)
          rcases hm.1 with h1 | h2
          · exact h1
          · exact False.elim (Set.disjoint_left.mp hdisj hz1 (hF₂E h2))
        · apply hF₂a (c.transfer (fromEdgeSet F₂) ?_) (hc.transfer _)
          intro z hz
          have hm := c.edges_subset_edgeSet hz
          rw [edgeSet_fromEdgeSet] at hm ⊢
          refine ⟨?_, hm.2⟩
          have hz2 : z ∈ E₂ := hall2 z (hce ▸ hz)
          rcases hm.1 with h1 | h2
          · exact False.elim (Set.disjoint_left.mp hdisj (hF₁E h1) hz2)
          · exact h2
    · rintro ⟨F₁, F₂⟩ ⟨⟨hF₁E, _, _⟩, ⟨hF₂E, _, _⟩⟩ ⟨F₁', F₂'⟩ ⟨⟨hF₁'E, _, _⟩, ⟨hF₂'E, _, _⟩⟩ heq
      dsimp only at heq
      ext x
      · constructor
        · intro hx
          have hx' : x ∈ F₁' ∪ F₂' := heq ▸ Or.inl hx
          exact hx'.resolve_right (fun hx2 => Set.disjoint_left.mp hdisj (hF₁E hx) (hF₂'E hx2))
        · intro hx
          have hx' : x ∈ F₁ ∪ F₂ := heq.symm ▸ Or.inl hx
          exact hx'.resolve_right (fun hx2 => Set.disjoint_left.mp hdisj (hF₁'E hx) (hF₂E hx2))
      · constructor
        · intro hx
          have hx' : x ∈ F₁' ∪ F₂' := heq ▸ Or.inr hx
          exact hx'.resolve_left (fun hx1 => Set.disjoint_left.mp hdisj (hF₁'E hx1) (hF₂E hx))
        · intro hx
          have hx' : x ∈ F₁ ∪ F₂ := heq.symm ▸ Or.inr hx
          exact hx'.resolve_left (fun hx1 => Set.disjoint_left.mp hdisj (hF₁E hx1) (hF₂'E hx))
    · rintro F ⟨hFG, hFa, hSF⟩
      refine ⟨(F ∩ E₁, F ∩ E₂), ⟨⟨Set.inter_subset_right,
        hFa.anti (fromEdgeSet_mono Set.inter_subset_left),
        Set.subset_inter (Set.subset_union_left.trans hSF) hS₁⟩,
        ⟨Set.inter_subset_right,
        hFa.anti (fromEdgeSet_mono Set.inter_subset_left),
        Set.subset_inter (Set.subset_union_right.trans hSF) hS₂⟩⟩, ?_⟩
      dsimp only
      rw [← Set.inter_union_distrib_left, hun, Set.inter_eq_left.mpr hFG]
  change C.ncard = A.ncard * B.ncard
  rw [← hbij.image_eq, hbij.injOn.ncard_image, Set.ncard_prod]

end OMA.Proof_uniform_forests_H2

theorem OMA.solution : OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1.H2 := by
  intro V _ G e f he hf hne _ _ hnocyc
  let E₁ : Set (Sym2 V) :=
    {z ∈ G.edgeSet | z = e ∨ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ e ∈ c.edges ∧ z ∈ c.edges}
  let E₂ : Set (Sym2 V) := G.edgeSet \ E₁
  have hE₁ : E₁ ⊆ G.edgeSet := fun _ hz => hz.1
  have hE₂ : E₂ ⊆ G.edgeSet := Set.sdiff_subset
  have hdisj : Disjoint E₁ E₂ := disjoint_sdiff_self_right
  have hun : E₁ ∪ E₂ = G.edgeSet := Set.union_sdiff_cancel hE₁
  have heE₁ : e ∈ E₁ := ⟨he, Or.inl rfl⟩
  have hfE₂ : f ∈ E₂ := by
    refine ⟨hf, ?_⟩
    rintro ⟨_, rfl | h⟩
    · exact hne rfl
    · exact hnocyc h
  have hcyc : ∀ (v : V) (c : G.Walk v v), c.IsCycle →
      (∀ z ∈ c.edges, z ∈ E₁) ∨ (∀ z ∈ c.edges, z ∈ E₂) := by
    intro v c hc
    by_cases hex : ∃ x ∈ c.edges, x ∈ E₁
    · left
      obtain ⟨x, hx_c, hx_E₁⟩ := hex
      intro z hz_c
      refine ⟨c.edges_subset_edgeSet hz_c, ?_⟩
      by_cases hze : z = e
      · exact Or.inl hze
      · right
        by_cases hxe : x = e
        · subst hxe
          exact ⟨v, c, hc, hx_c, hz_c⟩
        · by_cases hxz : x = z
          · subst hxz
            exact hx_E₁.2.resolve_left hxe
          · exact OMA.Proof_uniform_forests_H2.sameCycle_trans (Ne.symm hxe) hxz (Ne.symm hze)
              (hx_E₁.2.resolve_left hxe) ⟨v, c, hc, hx_c, hz_c⟩
    · right
      intro z hz_c
      exact ⟨c.edges_subset_edgeSet hz_c, fun hz1 => hex ⟨z, hz_c, hz1⟩⟩
  have h0 := OMA.Proof_uniform_forests_H2.forest_factor G E₁ E₂ hE₁ hE₂ hdisj hun hcyc
    ∅ ∅ (Set.empty_subset _) (Set.empty_subset _)
  have he1 := OMA.Proof_uniform_forests_H2.forest_factor G E₁ E₂ hE₁ hE₂ hdisj hun hcyc
    {e} ∅ (Set.singleton_subset_iff.mpr heE₁) (Set.empty_subset _)
  have hf1 := OMA.Proof_uniform_forests_H2.forest_factor G E₁ E₂ hE₁ hE₂ hdisj hun hcyc
    ∅ {f} (Set.empty_subset _) (Set.singleton_subset_iff.mpr hfE₂)
  have hef1 := OMA.Proof_uniform_forests_H2.forest_factor G E₁ E₂ hE₁ hE₂ hdisj hun hcyc
    {e} {f} (Set.singleton_subset_iff.mpr heE₁) (Set.singleton_subset_iff.mpr hfE₂)
  simp only [Set.empty_union, Set.union_empty, Set.singleton_union] at h0 he1 hf1 hef1
  rw [h0, he1, hf1, hef1]
  exact le_of_eq (by ring)
