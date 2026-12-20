import Mathlib

/-! Degree-four real expansions with an exact fifth-order remainder.
All operations are polynomial, including on the remainder slot. -/

namespace AMMSidon
noncomputable section
abbrev Five := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

namespace Five

def ev (t : ℝ) (x : Five) : ℝ :=
  x.1 + t * (x.2.1 + t * (x.2.2.1 + t * (x.2.2.2.1 +
    t * (x.2.2.2.2.1 + t * x.2.2.2.2.2))))

def con (v : ℝ) : Five := (v,0,0,0,0,0)

def sc (a : ℝ) (x : Five) : Five :=
  (a*x.1, a*x.2.1, a*x.2.2.1, a*x.2.2.2.1, a*x.2.2.2.2.1, a*x.2.2.2.2.2)

def plus (x y : Five) : Five :=
  (x.1+y.1, x.2.1+y.2.1, x.2.2.1+y.2.2.1, x.2.2.2.1+y.2.2.2.1,
   x.2.2.2.2.1+y.2.2.2.2.1, x.2.2.2.2.2+y.2.2.2.2.2)

def minus (x y : Five) := plus x (sc (-1) y)

def sh (t : ℝ) (x : Five) : Five :=
  (0,x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1+t*x.2.2.2.2.2)

def drop (x : Five) : Five :=
  (x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,0)

def mix (t : ℝ) (x y : Five) : Five :=
  (x.1*y.1,
   x.1*y.2.1+x.2.1*y.1,
   x.1*y.2.2.1+x.2.1*y.2.1+x.2.2.1*y.1,
   x.1*y.2.2.2.1+x.2.1*y.2.2.1+x.2.2.1*y.2.1+x.2.2.2.1*y.1,
   x.1*y.2.2.2.2.1+x.2.1*y.2.2.2.1+x.2.2.1*y.2.2.1+x.2.2.2.1*y.2.1+x.2.2.2.2.1*y.1,
   x.1*y.2.2.2.2.2+x.2.1*(y.2.2.2.2.1+t*y.2.2.2.2.2)+
    x.2.2.1*(y.2.2.2.1+t*(y.2.2.2.2.1+t*y.2.2.2.2.2))+
    x.2.2.2.1*(y.2.2.1+t*(y.2.2.2.1+t*(y.2.2.2.2.1+t*y.2.2.2.2.2)))+
    x.2.2.2.2.1*(y.2.1+t*(y.2.2.1+t*(y.2.2.2.1+t*(y.2.2.2.2.1+t*y.2.2.2.2.2))))+
    x.2.2.2.2.2*ev t y)

def sq (t : ℝ) (x : Five) := mix t x x

def rem3 (t : ℝ) (x : Five) : ℝ :=
  x.2.2.2.1+t*(x.2.2.2.2.1+t*x.2.2.2.2.2)

variable (t a : ℝ) (x y : Five)
@[simp] lemma ev_con : ev t (con a) = a := by simp [con, ev]
@[simp] lemma ev_sc : ev t (sc a x) = a * ev t x := by simp only [ev,sc]; ring
@[simp] lemma ev_plus : ev t (plus x y) = ev t x + ev t y := by simp only [ev,plus]; ring
@[simp] lemma ev_minus : ev t (minus x y) = ev t x - ev t y := by rw [minus, ev_plus, ev_sc]; ring
@[simp] lemma ev_sh : ev t (sh t x) = t * ev t x := by simp [ev, sh]
lemma ev_drop (h : x.1=0) : t * ev t (drop x) = ev t x := by simp [ev,drop,h]
@[simp] lemma ev_mix : ev t (mix t x y) = ev t x * ev t y := by
  simp only [ev, mix]
  ring
@[simp] lemma ev_sq : ev t (sq t x) = (ev t x)^2 := by rw [sq,ev_mix,pow_two]
lemma ev_prefix : ev t x = x.1 + t*x.2.1 + t^2*x.2.2.1 + t^3*rem3 t x := by
  unfold ev rem3
  ring

section
variable {α : Type*} [TopologicalSpace α] {z a : α → ℝ} {u v : α → Five}
@[fun_prop] lemma cont_sc (ha : Continuous a) (hu : Continuous u) :
    Continuous (fun i => sc (a i) (u i)) := by unfold sc; fun_prop
@[fun_prop] lemma cont_con (ha : Continuous a) :
    Continuous (fun i => con (a i)) := by unfold con; fun_prop
@[fun_prop] lemma cont_plus (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun i => plus (u i) (v i)) := by unfold plus; fun_prop
@[fun_prop] lemma cont_minus (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun i => minus (u i) (v i)) := by unfold minus; fun_prop
@[fun_prop] lemma cont_sh (hz : Continuous z) (hu : Continuous u) :
    Continuous (fun i => sh (z i) (u i)) := by unfold sh; fun_prop
@[fun_prop] lemma cont_drop (hu : Continuous u) :
    Continuous (fun i => drop (u i)) := by unfold drop; fun_prop
set_option maxHeartbeats 1200000 in
@[fun_prop] lemma cont_mix (hz : Continuous z) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun i => mix (z i) (u i) (v i)) := by unfold mix ev; fun_prop
@[fun_prop] lemma cont_sq (hz : Continuous z) (hu : Continuous u) :
    Continuous (fun i => sq (z i) (u i)) := by unfold sq; fun_prop
@[fun_prop] lemma cont_rem (hz : Continuous z) (hu : Continuous u) :
    Continuous (fun i => rem3 (z i) (u i)) := by unfold rem3; fun_prop
end
end Five
end
end AMMSidon
