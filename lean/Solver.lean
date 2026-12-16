/-
Two rational searches. Matrix tests, bit complexity and the execution
of basis reduction and enumeration are external.
-/
namespace Solver

open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem square (x : R) : 0≤x*x := by
  by_cases a : 0≤x
  · have := OrderedRing.mul_le_mul_of_nonneg_left a a
    grind
  · have : 0≤-x := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left this this
    grind

theorem lowerBound (t t₀ l m : R) (h : t<t₀+2) (k : t₀-l≤m) :
    t-(l+2)≤m := by grind

theorem atPrice (p w b r a m : R) (lo : 1/3≤p) (hi : p≤1/2)
    (u : m≤(w-r+b-a)/2) (v : m≤(w-r+2*(b-a))/3)
    (cost : 0≤p*r+(1-p)*a) : m≤p*w+(1-p)*b := by
  by_cases h : w-r≤b-a
  · have := OrderedRing.mul_le_mul_of_nonneg_left hi (show 0≤b-a-(w-r) by grind)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left lo (show 0≤w-r-(b-a) by grind)
    grind

theorem expansion (base d l h g p k u : Rat) :
    base+l+g+(k-p)*(d+h)=
      (base-u*d*d)+(l-2*u*d*h)-(-g+u*h*h)+(k-p)*(d+h)+u*(d+h)^2 := by grind

theorem completion (qxx qxc qcc lin : R) (eq : 2*qxc=lin) :
    lin-qxx=qcc-(qxx-2*qxc+qcc) := by grind

theorem slabRight (m c q s p k err eps : R)
    (h : m≤c-q+(k-p)*s+err) (z : 0≤q) (e : err≤eps*s) :
    (p-k-eps)*s≤c-m := by grind

theorem slabLeft (m c q s p k err eps : R)
    (h : m≤c-q+(k-p)*s+err) (z : 0≤q) (e : err≤ -eps*s) :
    (k-p-eps)*(-s)≤c-m := by grind

theorem scaleRight (s a : R) (h : 0≤s) (v : a≤1/1000000) :
    a*s≤s/1000000 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right v h
  grind

theorem boundRight (m c q err cap r : R)
    (h : m≤c-q+err) (e : err≤cap) (w : c-m+cap≤r) : q≤r := by grind

theorem centreInterval (s u d : R) (lo : -d≤s) (hi : s≤u) :
    (s-(u-d)/2)^2≤((u+d)/2)^2 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hi (show 0≤s+d by grind)
  grind

theorem containingBall (r w l x x₀ : R) (pos : 0≤l)
    (cost : w≤r) (slab : x≤x₀) (gain : l*x₀=r) : w+l*x≤2*r := by
  have := OrderedRing.mul_le_mul_of_nonneg_left slab pos
  grind

theorem translated (w w₀ a b c d : R) (lin : a=b) (sm : w-2*b+d≤w₀) (pd : 0≤d-c) :
    w-2*a+c≤w₀ := by grind

def cubic (p : Rat) := p^3-6*p^2+1

def detThree (a b c d e f : Rat) := a*d*f+2*b*c*e-a*e*e-d*c*c-f*b*b

theorem determinant (p : Rat) :
    detThree 4 (2*p-2) (2-2*p) (3+5*p) (1-p) (13*p-5)= -64*cubic p := by
  unfold detThree cubic
  grind

theorem upperLeft (p : Rat) :
    4*(3+5*p)-(2*p-2)^2= -4*(p^2-7*p-2) := by grind

theorem ternaryVector (p : Rat) :
    let u := -2*(p-1)*(p+1)
    let v := (p-2)*(p-1)
    let w := p*p-7*p-2
    4*u+(2*p-2)*v+(2-2*p)*w=0 ∧
    (2*p-2)*u+(3+5*p)*v+(1-p)*w=0 ∧
    (2-2*p)*u+(1-p)*v+(13*p-5)*w=16*cubic p := by
  dsimp only
  unfold cubic
  grind

-- Normalizing the last coordinate cancels the common factor of 16.
theorem normalizedCubic (p u v : Rat) (hu : (p*p-7*p-2)*u= -2*(p-1)*(p+1))
    (hv : (p*p-7*p-2)*v=(p-2)*(p-1)) :
    (p*p-7*p-2)*(((2-2*p)*u+(1-p)*v+(13*p-5))/16)=cubic p := by
  have h := (ternaryVector p).2.2
  have hu' := congrArg (fun t => (2-2*p)*t) hu
  have hv' := congrArg (fun t => (1-p)*t) hv
  grind

theorem ternaryGradient (p : Rat) :
    let u := -2*(p-1)*(p+1)
    let v := (p-2)*(p-1)
    let w := p*p-7*p-2
    2*v-2*w=8*(p+1) ∧
    2*u+5*v-w=8*(2-p) ∧
    -2*u-v+13*w=8*(2*p*p-11*p-4) := by
  dsimp only
  grind

theorem independent (a b c : Rat) (x : a+2*b-4*c=0)
    (y : a-b-11*c=0) (z : 2*c=0) : a=0 ∧ b=0 ∧ c=0 := by grind

theorem parityCompletion (a x c r b : Rat) (h : a*b=c) :
    a*x*x+2*c*x+r=a*(x+b)^2+(r-a*b*b) := by
  rw [← h]
  grind

theorem endpointCost (d q r p k x a delta : Rat) :
    (q+delta)+(k-p)*(r+a*x-d)=q+(k-p)*r+delta+(k-p)*(a*x-d) := by grind

theorem lowLens (d u w t v p : R)
    (gain : 0≤w) (slack : 0≤v) (score : w+v+(1/3-p)*(t-d)≤u) :
    (p-1/3)*(d-t)≤u := by grind

theorem highLens (d u w t v p : R)
    (gain : 0≤w) (slack : 0≤v) (score : w+v+(1/2-p)*(t-d)≤u) :
    (1/2-p)*(t-d)≤u := by grind

theorem transverse (u w v : R)
    (slack : 0≤v) (h : w+v≤u) : w≤u := by grind

theorem positiveRoot (x a : R) (z : x*x≤a*a) (v : 0≤a) :
    x≤a := by
  by_cases s : x≤a
  · exact s
  · have l : 0<a+x := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left (show a<x by grind) l
    grind

theorem eitherLens (x a b : R) (l : a*a≤x*x) (h : x*x≤b*b)
    (v : 0≤b) :
    a≤x ∧ x≤b ∨ a≤-x ∧ -x≤b := by
  by_cases r : 0≤x
  · exact Or.inl ⟨positiveRoot a x l r,positiveRoot x b h v⟩
  · have t : 0≤-x := by grind
    exact Or.inr ⟨positiveRoot a (-x) (by grind) t,positiveRoot (-x) b (by grind) v⟩

theorem midpoint (a b x : R) (lo : a≤x) (hi : x≤b) :
    (x-(b+a)/2)^2≤((b-a)/2)^2 := by
  have := centreInterval x b (-a) (by grind) hi
  grind

theorem floorTest (w b t : Int) :
    t≤min ((w+b)/2) ((w+2*b)/3) ↔ 2*t≤w+b ∧ 3*t≤w+2*b := by omega

theorem nearestOrder (v d t : Int) (pos : 0<d) (lo : 2*v-d≤2*t*d) (hi : 2*t*d≤2*v+d) :
    -d≤2*(d*t-v) ∧ 2*(d*t-v)≤d ∧ 1≤d := by grind

theorem pivotSwap (a b c d t u v x y : Rat)
    (swap : b*d=a*c+t*t) (p : b*u=t*x+a*y) (q : b*v=c*x-t*y) :
    b*d*x=t*(b*u)+a*(b*v) ∧ b*d*y=c*(b*u)-t*(b*v) := by
  rw [swap,p,q]
  grind

theorem sizeReduction (u v : R) (hi : 2*u≤v) (lo : -v≤2*u) :
    4*u*u≤v*v := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hi (show 0≤v+2*u by grind)
  grind

theorem successive (u v a b : R) (size : 4*u*u≤v*v)
    (h : 3*v*v≤4*(a*b+u*u)) : v*v≤2*(a*b) := by grind

theorem swapDrop {R : Type u} [Field R] [LT R] (u v a b c : R) (h : 4*(a*b+u*u)<3*v*v)
    (eq : c*v=a*b+u*u) : 4*(c*v)<3*(v*v) := by grind

theorem recursion (z t x a b r : Rat) (p : a*r=b*z-(a*x-t)^2) :
    b*z=(a*x-t)^2+a*r := by grind

theorem stepBudget (a b t r s : R) (p : 0<a) (eq : a*r=b*s-t*t) :
    0≤r ↔ t*t≤b*s := by
  constructor
  · intro h
    have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤a by grind)
    grind
  · intro h
    by_cases k : 0≤r
    · exact k
    · have := OrderedRing.mul_lt_mul_of_pos_left (show r<0 by grind) p
      grind

-- Second verification of the exact examples. With u=G(y-c), b=vᵀ(y-c)
-- and a=vᵀG⁻¹v, completing the square gives an interval for b.
theorem dualInterval (a b u r : R) (ha : 0<a) (hr : u≤r)
    (positive : ∀ x : R, 0≤u-2*b*x+a*x^2) :
    b*b≤r*a := by
  have h := positive (b/a)
  have eq : b/a*a=b := by grind
  have p := OrderedRing.mul_le_mul_of_nonneg_right h (show 0≤a by grind)
  have q := OrderedRing.mul_le_mul_of_nonneg_right hr (show 0≤a by grind)
  have s := congrArg (fun z => b*z) eq
  have t := congrArg (fun z => z*z) eq
  grind

theorem integerBox (a b k j : Int) (pos : 0<b) :
    -((k-a)/b)≤j ∧ j≤(a+k)/b ↔ -k≤b*j-a ∧ b*j-a≤k := by
  have rev : -((k-a)/b)≤j ↔ -j≤(k-a)/b := by omega
  rw [rev, Int.le_ediv_iff_mul_le pos, Int.le_ediv_iff_mul_le pos]
  grind

theorem siftParity (x r c : Int) :
    2*x+r<c ↔ x<(c-r+1)/2 := by omega

theorem toggled (v x : Int) :
    (x<v+1 ∧ ¬ x<v) ↔ x=v := by omega

theorem rectangle (w b a u : Int) :
    a-(w-u)-(b-u)-u=a-w-b+u := by omega

theorem halfOpen (x j n : Int) (p : 0≤j) (h : j≤1) :
    (0≤2*x+j ∧ 2*x+j<n) ↔ 0≤x ∧ x<(n-j+1)/2 := by omega

end Solver
