/-
Scalar comparisons for the four central words. The column integral
and geometric interpretation of the two excesses are external.
-/
namespace Central

theorem parity (x y t v : Int) (h : t=x+y+1) (j : v=y-x) :
    (t-v)%2=1 ∧ (v+t)%2=1 ∧ x=(t-v-1)/2 := by omega

theorem phaseStep (x v f : Int) (h : (v+f)%2=0) :
    (2*x+1+v< -f ↔ x<(-f-v)/2) ∧
    (-f-v)/2+(v+f)/2=0 := by omega

theorem interval (k i : Int) :
    (0≤i ∧ i<k ↔ 0<2*i+1 ∧ 2*i+1<2*k) := by omega

theorem independent (r c : Int) : r*c-(1-r)*(1-c)=r+c-1 := by grind

open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem prices (p q d : R) (i : 42522410/100000000≤p ∧ p≤42522411/100000000)
    (j : q=1-p) (k : d=q-p) :
    0<d ∧ 2*d<p ∧ p<q ∧ q<2*p ∧ q+(q-2*d)<1 ∧ d-q/2<0 := by grind

theorem common (w b i j : R) (h : w-b=i-j)
    (u : 0≤w ∧ 0≤b) (k : i=0 ∨ j=0) : w-i=b-j ∧ 0≤w-i := by grind

theorem choice (p a b r s u v x y z : R)
    (hv : 0≤v) (hu : 0≤u)
    (ht : r≤a ∧ s≤b ∧ 0≤r ∧ 0≤s ∧ r+s=p)
    (hr : z≤x+u) (hs : z≤y+v) :
    p*z≤r*x+s*y+a*u+b*v := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hr ht.2.2.1
  have := OrderedRing.mul_le_mul_of_nonneg_left hs ht.2.2.2.1
  have := OrderedRing.mul_le_mul_of_nonneg_right ht.1 hu
  have := OrderedRing.mul_le_mul_of_nonneg_right ht.2.1 hv
  rw [← ht.2.2.2.2]
  grind

theorem available (p a b : R) (i : 0≤p) (j : 0≤a) (k : 0≤b) (h : p≤a+b) :
    ∃ r s : R, r≤a ∧ s≤b ∧ 0≤r ∧ 0≤s ∧ r+s=p := by
  by_cases f : p≤a
  · exact ⟨p,0,by grind⟩
  · exact ⟨a,p-a,by grind⟩

theorem tightSum (p a b : R) (j : p≤a+b) (k : b≤p) :
    p-b≤a ∧ 0≤p-b ∧ p-b+b=p := by grind

theorem shift {R : Type u} [Field R] (p b r s : R) :
    (p-b)*r+b*s=p*r-b*(r-s) := by grind

theorem white (p b v u r s : R) (h : r= -v) (j : b*(r-s)=u) :
    (p-b)*r+b*s+p*v+u=0 := by grind

theorem black (p q d b v u r s : R) (h : r=v) (i : q-p=d) (j : b*(r-s)=d*v-u) :
    (q-b)*r+b*s=p*v+u := by grind

theorem deficit (p q d b : R) (h : d=q-p) (j : b≤d) :
    p≤q-b := by grind


theorem support (v f p u : R) :
    p*(-(v+f)/2)+p*v+u=u-p*(-v+f)/2 := by grind

theorem positive {R : Type u} [Field R] (v f q d u : R) :
    d*v-u-q*(v-f)/2=d*f-u-(q/2-d)*(v-f) := by grind

theorem trapezoid (p i f : R) :
    p*(i*f-f*f/2)+p*(i-f)*(i-f)=p*i*i/2+p*(i-f)*(i-f)/2 := by grind

theorem plateau (p i f : R) :
    p*i*(-f)+p*i*i=p*i*i/2+p*((i-f)*(i-f)-f*f)/2 := by grind

theorem average (e a j : R) :
    ((e+a-j)*(e+a-j)+(e-a-j)*(e-a-j))/2=(e-j)*(e-j)+a*a := by grind

theorem rescale (p k i j t : R)
    (a : 0≤2*k*j*j-p*i*i) (b : 0≤2*k*j-p*i) (c : 0≤k) (d : 0≤t) :
    p*((i+t)*(i+t)-t*t)≤2*k*(j+t)*(j+t) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right b d
  have := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_right c d) d
  grind

theorem ratio (i j f : R) (a : 0≤f) (h : i≤j) :
    (i-f)*j≤(j-f)*i := by
  have := OrderedRing.mul_le_mul_of_nonneg_left h a
  grind

theorem leftGap (s e j : R) (p : 0≤s) (q : e≤0) (r : 0≤e+s-j)
    (t : 0≤j) : (e+s-j)*(e+s-j)≤s*s := by
  have := OrderedRing.mul_le_mul_of_nonneg_right (show e+s-j≤s by grind) r
  have := OrderedRing.mul_le_mul_of_nonneg_right (show e+s-j≤s by grind) p
  grind

theorem intervalUpper (a b c d : R)
    (u : a≤b) (v : c≤d) (x : R) (i : 0≤x) :
    a+x*c≤b+x*d := by
  have := OrderedRing.mul_le_mul_of_nonneg_left v i
  grind

theorem variation (v w u t : R)
    (x : 0≤t ∧ t≤1) (h : 0≤u) (g : w-v≤u) :
    (w-v)*t≤u := by
  have := OrderedRing.mul_le_mul_of_nonneg_right g x.1
  have := OrderedRing.mul_le_mul_of_nonneg_left x.2 h
  grind

theorem pairExchange (a b i j : R) (x : a-b≤i-j) : a-i≤b-j := by grind

theorem absorb (a m : R) (x : a*a≤4*m) :
    13*a-m/1000≤169000 := by
  have n : 0≤(a-26000)*(a-26000) := by
    by_cases h : 0≤a-26000
    · have := OrderedRing.mul_le_mul_of_nonneg_right h h
      grind
    · have j : 0≤26000-a := by grind
      have := OrderedRing.mul_le_mul_of_nonneg_right j j
      grind
  grind

theorem collect (r c m s a w b p z : R) (i : a≤w+b+40)
    (j : b≤r+s/2+c-m/1000+13*z+p) (k : z*z≤4*m) :
    a≤w+r+s/2+c+p+169040 := by
  have := absorb z m k
  grind

end Central
