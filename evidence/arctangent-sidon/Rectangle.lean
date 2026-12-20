import Five

/- A normalized repeated-sum test for reciprocal arctangent pole labels.
The formal variable is the inverse square of the least geometric value. -/
namespace AMMSidon
noncomputable section
open Five

def a : ℝ := -5/24
def b : ℝ := 13/384
def c : ℝ := -16385/580608
def d : ℝ := 359393/7962624

def expansion (t e : ℝ) : ℝ :=
  1 + t * (a + t * (b + t * (c + t * (d + t*e))))

def sample (s e : ℝ) : Five := (1,a*s,b*s^2,c*s^3,d*s^4,e*s^5)
lemma sample_value (t s e : ℝ) : ev t (sample s e) = expansion (t*s) e := by
  simp only [ev,sample,expansion]
  ring

def shifted (t s : ℝ) (p : Five) := minus (sq t p) (sh t (con (2*a*s)))

def del (t : ℝ) (p q r s : Five) : Five :=
  sc (-24/5) (minus (mix t p s) (mix t q r))

def dif (t x y : ℝ) (p q r s : Five) : Five :=
  sc 9 (minus (mix t (shifted t 1 p) (shifted t (x*y) s))
              (mix t (shifted t x q) (shifted t y r)))

def avgP (t : ℝ) (p q r s : Five) : Five :=
  sc (1/2) (plus (mix t p s) (mix t q r))

def avgQ (t x y : ℝ) (p q r s : Five) : Five :=
  sc (1/2) (plus (plus (sc (x*y) (sq t p)) (sq t s))
                   (plus (sc y (sq t q)) (sc x (sq t r))))

def composite (t x y : ℝ) (D F P Q : Five) : Five :=
  minus (minus (mix t (sq t D) Q) (sc (1/2) (mix t (mix t D F) P)))
    (sh t (minus (plus (sc (117/560) (sq t F)) (sc (5/63) (sq t (sq t D))))
          (sc (25/14*x*y) (sq t D))))

def rect (t x y : ℝ) (p q r s : Five) : Five :=
  composite t x y (drop (del t p q r s)) (drop (drop (dif t x y p q r s)))
    (avgP t p q r s) (avgQ t x y p q r s)

def box (t x y h i j k : ℝ) : Five :=
  rect t x y (sample 1 h) (sample x i) (sample y j) (sample (x*y) k)

def leading (x y : ℝ) : ℝ :=
  let u := (1-x)*(1-y)
  let v := (1+x)*(1+y)
  (-13)*u^2*v*(53275*u^2+19692*v^2-385200*x*y)/5644800

theorem zeros (t x y h i j k : ℝ) :
    let A := del t (sample 1 h) (sample x i) (sample y j) (sample (x*y) k)
    let B := dif t x y (sample 1 h) (sample x i) (sample y j) (sample (x*y) k)
    A.1 = 0 ∧ B.1 = 0 ∧ B.2.1 = 0 := by
  simp only [del, dif, shifted, sample, mix, minus, plus, sc, sh, con, Five.sq]
  constructor
  · ring
  constructor <;> ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem low (t x y h i j k : ℝ) :
    let W := box t x y h i j k
    W.1 = 0 ∧ W.2.1 = 0 ∧ W.2.2.1 = leading x y := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [box,rect,composite,del,dif,avgP,avgQ,shifted,sample,drop,
      mix, minus, plus, sc, sh, con, Five.sq, a,b,c,d,leading] <;> ring

end
end AMMSidon
