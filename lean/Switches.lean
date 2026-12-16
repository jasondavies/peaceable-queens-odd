/-
Line thresholds, parity and moments. The half-price localization step
uses the stability and section inequalities as explicit inputs.
-/
namespace Switches

theorem parity (n h a b c s l m r : Int) (x : n%2=1) :
    (2*(h+3*a-2*b+3*c+s+2*l-3*m+2*r)-7*n)%2=1 := by omega

theorem rotation (n x y h a b c s l m r : Int) (p : a≤b ∧ b≤c) (j : l≤m ∧ m≤r) :
    (n-1-y<n-h ↔ ¬y<h) ∧
    (n-1-x<n-c ∨ n-b≤n-1-x ∧ n-1-x<n-a ↔ ¬(x<a ∨ b≤x ∧ x<c)) ∧
    (n-1-x+(n-1-y)<2*n-1-s ↔ ¬x+y<s) ∧
    (x-y<1-r ∨ 1-m≤x-y ∧ x-y<1-l ↔ ¬(y-x<l ∨ m≤y-x ∧ y-x<r)) := by omega

theorem central (h b x y : Int) :
    (y-h-(x-b))+(h-b)=y-x ∧
    (x+y+1-h-b-(y-h-(x-b)))%2=1 ∧
    (y<h ↔ 2*(y-h)+1<0) ∧ (b≤x ↔ 0<2*(x-b)+1) := by omega

theorem secondClass (k j : Int) (e : j=0 ∨ j=1) :
    (k%2=j → k-1<k ∧ k≤k+1 ∧ (k-1)%2≠j) ∧
    (k%2≠j → (k-1)%2=j ∧ (k+1)%2=j) := by omega

theorem columns (x y l s : Int) :
    (0≤y ∧ y-x<l ∧ x+y<s ↔ 0≤y ∧ y<min (x+l) (s-x)) ∧
    min (x+l) (s-x)=x+l-max (2*x+l-s) 0 := by omega

theorem arithmetic (x : Int) : (x+1)*(x+1)/4=x+(x-1)*(x-1)/4 := by
  have : (x+1)*(x+1)=4*x+(x-1)*(x-1) := by grind
  omega

theorem fraction (x : Int) : x*x-4*(x*x/4)=x%2 := by
  let y := x/2
  have t : x=2*y ∨ x=2*y+1 := by unfold y; omega
  rcases t with h|h
  · have : x*x=4*(y*y) := by grind
    omega
  · have : x*x=4*(y*y+y)+1 := by grind
    omega

theorem matchPhase (s l c : Int) : (2*c-1+l-s)%2=1 ↔ l%2=s%2 := by omega

theorem reflect (s l n : Int) :
    (2*n-1-s)%2=1-s%2 ∧ (1-l)%2=1-l%2 := by omega

theorem tailStep (r : Int) : r*r+2*r+1=(r+1)*(r+1) := by grind

open Std Lean.Grind
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem padded (n x e : R) (a : 200000000000000≤x)
    (b : n=x*x) (c : e≤(n/160+7*(22*n+121)/48+55/128)) :
    e≤4*n ∧ 4*n*45158400000≤n*n := by
  have v := OrderedRing.mul_le_mul_of_nonneg_right a (show 0≤x by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right
    (show 4*45158400000≤n by grind) (show 0≤n by grind)
  grind

theorem distances (x u v : R) (a : 200000000000000≤x)
    (h : u*u≤6000*x*x) (k : u+v≤5216*x+84) (p : 0≤u) :
    u+500≤100*x ∧ v+500≤6000*x := by
  by_cases c : 80*x≤u
  · have := OrderedRing.mul_le_mul_of_nonneg_right c p
    have := OrderedRing.mul_le_mul_of_nonneg_left c (show 0≤80*x by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_right a (show 0≤x by grind)
    grind
  · grind

theorem margin (x n : R) (a : 200000000000000≤x) (b : n=x*x) :
    n/130≤(3*n/192-64-2*(100*x+6000*x))/2 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right a (show 0≤x by grind)
  grind

theorem halfPrice (w b a f h k t r s : R)
    (u : w≤a+f+r-h) (v : b≤a-f+s-k) (m : r+s≤h+k+2*t) :
    (w+b)/2≤a+t := by grind

theorem restoration (x n j g l : R)
    (a : 200000000000000≤x) (z : n=x*x) (u : 1≤j)
    (c : 0≤g) (b : g≤12*(500000000+j)) (d : l≤50*x) :
    1/2+g*l/3 < j*n/130-n/160 := by
  have t : 0≤x := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left d c
  have := OrderedRing.mul_le_mul_of_nonneg_right b t
  have := OrderedRing.mul_le_mul_of_nonneg_left u t
  have v := OrderedRing.mul_le_mul_of_nonneg_right a t
  have := OrderedRing.mul_le_mul_of_nonneg_left v (show 0≤j by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right u (show 0≤n by grind)
  subst n
  grind


theorem windows (n : R) (z : 10^13≤n) :
    n/48+1<n/46 ∧ n/32+1<n/30 := by grind

theorem imbalance (n H A B C S L M W : R) :
    (H-n/2)+3*(A-n/4)-2*(B-n/2)+3*(C-3*n/4)+(S+1/2-n)+
        2*(L-1/2+n/3)-3*(M-1/2)+2*(W-1/2-n/3)=
      H+3*A-2*B+3*C+S+2*L-3*M+2*W-7*n/2 := by grind

theorem moment (x a : R) :
    (x+1/2)*(x+1/2)-(x-1/2)*(x-1/2)=2*x ∧
    (x+1)*(x+1)-(x-1)*(x-1)=4*x ∧
    (x-a)*(x-a)=x*x-2*a*x+a*a := by grind

theorem parities (t a : R) :
    ((t-a)*(t-a)+(t+a)*(t+a))/2=t*t+a*a := by grind

theorem correction (u v w : R) :
    ((u-1/4)+(v-1/4)+2*(w-1/4))/4+1/2=(u+v+2*w)/4+1/4 := by grind

theorem outer (h r : R) :
    (h-r)*(h-r+1)/2=(h-(r-1/2))*(h-(r-1/2))/2-1/8 := by grind

theorem left {R : Type u} [Field R] (a m : R) : a*(a-1)/2+a*m=a*a/2+a*(m-1/2) := by grind

theorem right {R : Type u} [Field R] (b c l : R) :
    (c-b)*(b+c-1)/2+(c-b)*l=(c*c-b*b)/2+(c-b)*(l-1/2) := by grind

theorem upper (c l s : R) :
    2*c-1+l-s=2*c+(l-1/2)-(s+1/2) := by grind

theorem phaseCost (p q s l r u v : R) (e : p+q=1) :
    p*(-(s+l+2*r)/4+u/2)+q*(-(s+r+2*l)/4+v/2)=
      -(s+(1+q)*l+(1+p)*r)/4+(p*u+q*v)/2 := by
  rw [show q=1-p by grind]
  grind

theorem translate (m u : R) : u*u/2-u*(m+u)=(m*m-(m+u)*(m+u))/2 := by grind

end Switches
