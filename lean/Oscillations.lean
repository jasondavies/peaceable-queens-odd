/-
Scalar identities for the limiting loss, the vertical sections and the
two overlap comparisons. Lattice dynamics and measure arguments are external.
-/
namespace Oscillations

open Std Lean.Grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem interpolate (p q h w b m : R) (a : p≤q) (c : q≤h)
    (j : m≤p*w+(1-p)*b) (k : m≤h*w+(1-h)*b) :
    m≤q*w+(1-q)*b := by
  by_cases u : w≤b
  · have := OrderedRing.mul_le_mul_of_nonneg_left c (show 0≤b-w by grind)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right a (show 0≤w-b by grind)
    grind

def smaller [DecidableRel (fun a b : R => a ≤ b)] (a b : R) := if a≤b then a else b
def larger [DecidableRel (fun a b : R => a ≤ b)] (a b : R) := if a≤b then b else a

theorem cost [DecidableRel (fun a b : R => a ≤ b)] (p a b d v : R) :
    v+p*d-smaller (v+a*d) (v+b*d)=larger ((p-a)*d) ((p-b)*d) := by
  unfold larger smaller
  split <;> split <;> grind

theorem difference (s x t u : R) (h : s=x+u) (ht : t=2*x*u) :
    (x*x-s*s)/12= -t/12-u*u/12 := by grind

theorem leading {R : Type u} [Field R] (x y z r t : R) (h : x=y*z) (j : r*z=t) :
    x*r=y*t := by rw [h, ← j]; grind

theorem verticalSection [DecidableRel (fun a b : R => a ≤ b)] (a b u m t h v w : R)
    (j : a*v= -(t+6*m)) (k : b*w=t+6*m) (x : 0<a) (y : 0<b) :
    (u+larger v w≤h ↔ -a*(h-u)-6*m≤t ∧ t≤b*(h-u)-6*m) := by
  unfold larger
  constructor
  · intro i
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show v≤h-u by grind) (show 0≤a by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left
      (show w≤h-u by grind) (show 0≤b by grind)
    grind
  · intro i
    have hv : v≤h-u := by
      by_cases r : v≤h-u
      · exact r
      · have := OrderedRing.mul_pos x (show 0<v-(h-u) by grind)
        grind
    have hw : w≤h-u := by
      by_cases r : w≤h-u
      · exact r
      · have := OrderedRing.mul_pos y (show 0<w-(h-u) by grind)
        grind
    grind

theorem width {R : Type u} [Field R] (a b h u m : R) :
    (b*(h-u)-6*m)-(-a*(h-u)-6*m)=(a+b)*(h-u) := by grind

theorem lengthBound (h u m t a b : R)
    (p : 0≤u) (q : u≤h) (k : -14*u≤m) (l : m≤14*u)
    (hi : a≤3412) (v : b≤81)
    (j : -a*(h-u)-6*m≤t) (w : t≤b*(h-u)-6*m) :
    -3412*h+3327*u≤t ∧ t≤84*h := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hi (show 0≤h-u by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right v (show 0≤h-u by grind)
  grind

theorem vertical (h u v t s : R) (lo : -3412*h+3327*u≤t)
    (hi : s≤84*h) (r : v≤u) :
    s-t≤3496*h-3327*v := by grind

theorem overlap {R : Type u} [Sub R] [LE R] [DecidableRel (fun a b : R => a ≤ b)]
    (a b c d r : R) (p : r≤b-a) (q : r≤d-c)
    (u : r≤b-c) (v : r≤d-a) :
    r≤smaller b d-larger a c := by
  unfold larger smaller
  split <;> split <;> grind

-- Let f=d x₀, e=d x and r=d |x-x₀|. The four upper bounds
-- are the widths and crossed lengths after allowing for the shear.
theorem cone (f e r t h m : R) (ht : 3≤t) (hf : 13644*f=t+3)
    (hu : e≤f+r) (hl : f≤e+r)
    (hm : m≤3491*(h-2*(f+r))) :
    m≤3491*(h-2*e) ∧ m≤3491*(h+2*e) ∧
    m≤80*(h-2*e)+3411*(h+2*e)-t-3 ∧
    m≤3411*(h-2*e)+80*(h+2*e)+t-3 := by grind

theorem radial (h z d x c : R) (hx : x*x≤c*c) :
    3491*(h-z-(d+c)*(d+c))≤3491*((h-z-x*x-d*d)-2*(d*c)) := by grind

-- The lower bound is (2·55·3491/3) times the integral of
-- (1/64-z²)³ from 5371/50000 to 1/8. Clear denominators using
-- L = 1/8 - 5371/50000 = 879/50000 and expand in 1/8-z.
theorem integral :
    let a := 879
    let b := 50000
    4*3*26880*b^7 + 100000*2*55*3491*a^4*(1008*a*b^2+3840*a^3) <
      100000*2*55*3491*a^4*(105*b^3+3360*a^2*b) := by decide

theorem atMost (k m : Nat) (h : m≤k) (j : 0<k → m<k) :
    (if k=0 then 0 else 1)+m≤k := by split <;> omega

theorem loss (p mass total : R) (u : p+mass≤total)
    (v : total<28238/1000000) (w : 4/100000<mass) :
    p<282/10000 := by grind

theorem dyadic : (164:Nat)^14<2^10*100^14 ∧ 2^11*100^14<173^14 ∧
    2*100^14<106^14 ∧ 8^7=2^21 := by decide

end Oscillations
