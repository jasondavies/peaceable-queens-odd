/-
Exact balancing and surplus, followed by the two square completions.
The moment equalities themselves come from counting board sections.
-/
namespace Program

def cap (w b : Int) := min ((w+b)/2) ((w+2*b)/3)

def raiseWhite (w b : Int) := (max (b-w) 0)/2
def raiseBlack (w b : Int) := (max (w-b) 0)/3

theorem active (w b : Int) :
    (w≤b → cap w b=(w+b)/2) ∧ (b≤w → cap w b=(w+2*b)/3) := by
  unfold cap
  omega

theorem attain (w b : Int) :
    let a := raiseWhite w b
    let c := raiseBlack w b
    0≤a ∧ 0≤c ∧ (a=0 ∨ c=0) ∧
      min (w+a-2*c) (b-a+c)=cap w b := by
  unfold raiseWhite raiseBlack cap
  dsimp
  omega

theorem room (w b e : Int) (h : 20*(w-b)≤e) (k : 20*(b-w)≤e) :
    40*raiseWhite w b≤e ∧ 60*raiseBlack w b≤e := by
  unfold raiseWhite raiseBlack
  omega

theorem exchangeBound (w b a c i f g : Int)
    (j : 0≤a) (k : 0≤c) (m : 0≤i) (u : 0≤f) (v : 0≤g) :
    min (w+a-2*c-i-f) (b-a+c-g) ≤ cap w b := by
  unfold cap
  omega

theorem strictAxis (w b a c i f g : Int)
    (j : 0≤a) (k : 0≤c) (m : 0≤i) (u : 0≤f) (v : 0≤g)
    (s : cap w b≤w+a-2*c-i-f) (t : cap w b≤b-a+c-g) :
    min f g=0 := by
  unfold cap at *
  omega

theorem noCommonLoss (w b a c i f g : Int)
    (j : 0≤a) (k : 0≤c) (m : 0≤i) (u : 0≤f) (v : 0≤g)
    (s : cap w b≤w+a-2*c-i-f) (t : cap w b≤b-a+c-g)
    (z : f≤2*g) (y : g≤3*f) :
    f=0 ∧ g=0 := by
  have := strictAxis w b a c i f g j k m u v s t
  omega

theorem surplus (w b a c i : Int)
    (j : 0≤a) (k : 0≤c) (m : 0≤i)
    (s : cap w b≤w+a-2*c-i) (t : cap w b≤b-a+c) :
    (w+a-2*c-i)+(b-a+c)≤2*cap w b+2 ∧
    i≤2 ∧ (w≤b → i+c≤1) ∧ (b≤w → i+a≤2) := by
  unfold cap at *
  omega

def lossW (h a b c s l r : Int) := h+a+b+c+s+l+2*r
def lossB (h a b c s l r : Int) := 3*h+a+b+c+2*s+2*l+r

theorem lossComparison (h a b c s l r : Int) (x : 0≤h) (y : 0≤a) (z : 0≤b)
    (u : 0≤c) (v : 0≤s) (p : 0≤l) (q : 0≤r) :
    let f := lossW h a b c s l r
    let g := lossB h a b c s l r
    0≤f ∧ 0≤g ∧ f≤2*g ∧ g≤3*f ∧
      (f=0 → h=0 ∧ a=0 ∧ b=0 ∧ c=0 ∧ s=0 ∧ l=0 ∧ r=0) := by
  unfold lossW lossB
  dsimp
  omega

theorem exactReduction (w b a c i f g actual : Int)
    (j : 0≤a) (k : 0≤c) (m : 0≤i) (u : 0≤f) (v : 0≤g)
    (s : actual≤w+a-2*c-i-f) (t : actual≤b-a+c-g)
    (attained : cap w b≤actual) :
    actual=cap w b := by
  have := exchangeBound w b a c i f g j k m u v
  omega

theorem balance (w b a c : Int) :
    (w+a-2*c)+(b-a+c)=w+b-c ∧ (w+a-2*c)+2*(b-a+c)=w+2*b-a := by omega

theorem doubledPhase (raw j z : Int) (h : j=0 ∨ j=1)
    (a : z%4=(1-2*(raw%2))%4) :
    ((2*raw-1+(2*j-1)*z)%4)=2-2*j := by
  rcases h with h|h
  · subst j
    omega
  · subst j
    omega

theorem firstMoment (v f : Int) (par : v%2=f%2) :
    v-(v-f)/2=(v+f)/2 := by omega

theorem fixedMass (h a b c s l i j k r : Int) :
    h+3*a-2*b+3*c+s+2*l-3*(i-j+k)+2*r=
    h+3*a-2*b+3*c+s+2*l-3*i+3*j-3*k+2*r := by omega

theorem noVacant (g e e' t : Int) (v : g=1) (w : 1<e) (h : e≤e'+1)
    (a : t≠0) (b : (g+t=1 ∧ 0<e') ∨ (g+t= -1 ∧ e'<0)) : False := by omega


open Std Lean.Grind

theorem paritySum (k f a b : Rat) :
    (k-a-f-b)^2/8-1/8+(k+a-f+b)^2/8-1/8 =
      (k-f)^2/4+(a+b)^2/4-1/4 := by grind

theorem parityMoment (x d s g : Rat)
    (h : x+1/4=d*d+2*s) (k : x=2*g) :
    g=(d*d-1/4)/2+s := by grind

theorem changeBlack (v t f : Rat) :
    (v+f)/2-(v-2*t+f)/2=t := by grind

theorem physicalWhite (s l r k h a b c t p q i j f : Rat) :
    1/2-(h+a+b+c)-(s*s+2*t+l*l+2*p+2*(r*r+2*q))/4+s*l/2+
      1/8-(k*k-1/4)/2-i+j-f =
    3/4-(s-l)^2/4-r*r/2-k*k/2-(h+a+b+c+t/2+p/2+q)-i+j-f := by grind

theorem physicalBlack (s l r k h a b c t p q j f : Rat) :
    1/2-(h+a+b+c)-(s*s+2*t+r*r+2*q+2*(l*l+2*p))/4+s*r/2+
      (k*k-1/4)/2-(k+s)^2/4+1/4-2*h-t/2-j+f/2 =
    5/8-(s-r)^2/4-l*l/2+k*k/2-(k+s)^2/4-(3*h+a+b+c+t+p+q/2)-j+f/2 := by grind

theorem sectionSquare (a f g : Rat)
    (k : a-f=2*g+1) :
    g*(g+1)/2=(a-f)^2/8-1/8 := by rw [k]; grind

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R]

theorem sectionRanges (e u i j k : R) (n : 100≤e) (a : 250*e≤100*u)
    (b : 16*e≤100*i) (c : 46*e≤100*j) (d : 100*j≤49*e)
    (p : 155*e≤100*k) (q : 100*k≤159*e) :
    -i+e/16< -e/20 ∧ e/3<j-e/16 ∧ j+e/16<3*e/5 ∧
    7*e/5<k-e/16 ∧ k+e/16<2*e ∧ k+e/16<u := by grind

theorem whiteEmpty (x y v e : R) (t : 0<e) (h : -e/100≤x)
    (a : x+y≤ -e+e/100) (j : v=y-x) : v< -9*e/10 := by grind

theorem forcedColumn (y v e : R) (a : 0<e)
    (b : -e/100≤y) (c : 2*y-v≤ -e+e/100) : y-v< -e/100 := by grind

theorem rowWindow (y v e : R) (a : 100≤e)
    (b : -e/100≤y ∧ y≤e/100)
    (h : -e-e/100≤2*y-v ∧ 2*y-v≤ -e+e/100+2) :
    3*e/5<v ∧ v<7*e/5 := by grind

theorem allowed (e d : R) (n : 100≤e) (p : 30*d≤e) :
    d+1+e/100≤e/16 := by grind

theorem entry (u e x w b sw sb h s l r i j k : R)
    (n : 0≤u) (p : 1000000000*u≤x) (q : 14*x≤100*e)
    (a : -10*u≤w-b ∧ w-b≤10*u)
    (h0 : 0≤h ∧ h≤29*u) (s0 : 0≤s ∧ s≤30000*u)
    (l0 : 0≤l ∧ l≤8*u) (r0 : 0≤r ∧ r≤8*u)
    (i0 : 0≤i) (j0 : 0≤j) (k0 : 0≤k) (m : i+j+k≤3000000*u)
    (t : w-b=sw-sb+2*h+s/2+l/2-r/2-i+2*j-3*k/2) :
    -e≤20*(sw-sb) ∧ 20*(sw-sb)≤e := by grind

theorem transfer {R : Type u} [Field R] (w b f g a c i : R) :
    w+a-2*c-i-f + (b-a+c-g) = w+b-c-i-f-g ∧
    w+a-2*c-i-f + 2*(b-a+c-g) = w+2*b-a-i-f-2*g := by grind

/- Six-dimensional projection and parity reduction. -/

def proj (h a b c m l r i j : Int) :=
  (a+h+r,b+h+r-j,c-h-j,m,l+2*h+j,i-r-2*h+j)

theorem zeroFibre (h a b c m l r i j : Int)
    (p : proj h a b c m l r i j=(0,0,0,0,0,0)) :
    ∃ d t u : Int, h= -d ∧ a= -t ∧ b=d-t+u ∧ c=u ∧ m=0 ∧
      l=d-u ∧ r=d+t ∧ i= -2*d+t-u ∧ j=d+u := by
  simp only [proj,Prod.mk.injEq] at p
  exact ⟨-h,-a,c,by omega⟩

theorem invariant (h a b c m l r i j d t u : Int) :
    proj (h-d) (a-t) (b+d-t+u) (c+u) m (l+d-u) (r+d+t) (i-2*d+t-u) (j+d+u) =
    proj h a b c m l r i j := by
  simp [proj]
  grind

theorem onto (x y z q a b : Int) :
    proj 0 x y z q a 0 b 0=(x,y,z,q,a,b) := by
  simp [proj]

def sigma (h a b c m l r g : Int) := g-h-3*a+2*b-3*c-2*l+3*m-2*r

theorem parityShifts (h a b c m l r g i j d t u : Int) :
    sigma (h-d) (a-t) (b+d-t+u) (c+u) m (l+d-u) (r+d+t) g =
      sigma h a b c m l r g-d-t+u ∧
    m+(i-2*d+t-u)+(j+d+u)=m+i+j-d+t := by
  unfold sigma
  omega

theorem parityReversal (a h : Int) :
    (1-2*((a+2*h+1)%2))= -(1-2*(a%2)) := by omega

theorem liftProgression (n h a b c s l i j r t : Int) :
    let m := n-12*t
    2*(h-6*t)-m=2*h-n ∧ 4*(a-3*t)-m=4*a-n ∧
    2*(b-6*t)-m=2*b-n ∧ 4*(c-9*t)-3*m=4*c-3*n ∧
    s-12*t-m=s-n ∧ 3*(l+4*t)+m=3*l+n ∧ 3*(r-4*t)-m=3*r-n ∧
    (h-6*t)-(b-6*t)-i=h-b-i ∧ j+(b-6*t)-(h-6*t)=j+b-h ∧
    (s-12*t)%2=s%2 ∧ (l+4*t)%2=l%2 ∧ (r-4*t)%2=r%2 := by
  dsimp
  omega

theorem firstBound (w b : Int) (h : w≤b+1) :
    min ((w+b)/2) ((w+2*b)/3)=(w+b)/2 := by omega

theorem shifted (w b u v j : Int) (h : w-b≤2) (n : 1≤j) (p : u-v= -j) :
    min ((w+u+(b+v))/2) (((w+u)+2*(b+v))/3)=(w+b+u+v)/2 := by omega

theorem fromMaxSum (w b a d t s : Int) (h : w+b≤s)
    (j : t≤min ((w+a+(b+d))/2) ((w+a+2*(b+d))/3)) :
    t≤(s+a+d)/2 := by omega

theorem noPhaseChange (s l r k d : Int) :
    (s+2*d)-(l+2*d)=s-l ∧ (s+2*d)%2=s%2 ∧ (r+k)%2=(r+k+2*d)%2 := by omega

def white (h a b c m l r i j g : Rat) :=
  let s := g-h-3*a+2*b-3*c-2*l+3*m-2*r
  let u := b-h
  let k := m+u+i+j;
  -(h^2+a^2+b^2+c^2)/2-s^2/4-l^2/4-r^2/2+h*a+c*s-a*m+h*r-b*l+s*l/2+
     (-(u+i)^2+(u-j)^2-(u-k)^2)/2

def black (h a b c m l r i j g : Rat) :=
  let s := g-h-3*a+2*b-3*c-2*l+3*m-2*r
  let e := h+b-s
  let k := m+b-h+i+j;
  -(h^2+a^2+b^2+c^2)/2-s^2/4-l^2/2-r^2/4+h*c+a*s-c*m+h*l-b*r+s*r/2+
     (k^2-j^2)/2-(k-e)^2/4

def commonShift (a b c m l r i g : Rat) :=
  (-8*a+2*b-8*c+8*m-8*l-8*r+2*i+2*g)/18

def whiteShift (h a b c m l r i g : Rat) :=
  (h-a+2*b-5*c+3*m-l-4*r-2*i+g)/7

def blackShift (h a b c m l r i j g : Rat) :=
  (2*h+8*a-4*b+4*c-7*m+6*l+3*r+i-j-2*g)/8

def gain (x d : Rat) := x*x-(d-x)^2

theorem completeWhite (h a b c m l r i j g d t u : Rat) :
    white (h-d) (a-t) (b+d-t+u) (c+u) m (l+d-u) (r+d+t) (i-2*d+t-u) (j+d+u) g =
      white h a b c m l r i j g+9*gain (commonShift a b c m l r i g) d/2+
        7*gain (whiteShift h a b c m l r i g) t/4 := by
  unfold white gain commonShift whiteShift
  dsimp only
  grind

theorem completeBlack (h a b c m l r i j g d t u : Rat) :
    black (h-d) (a-t) (b+d-t+u) (c+u) m (l+d-u) (r+d+t) (i-2*d+t-u) (j+d+u) g =
      black h a b c m l r i j g+9*gain (commonShift a b c m l r i g) d/2+
        2*gain (blackShift h a b c m l r i j g) u := by
  unfold black gain commonShift blackShift
  dsimp only
  grind


theorem nearestDominates (x d t : Rat) (h : (d-x)^2≤(t-x)^2) :
    gain x t≤gain x d := by unfold gain; grind

theorem simultaneous (d t u a b c : Rat) (i : d≤a) (j : t≤b) (k : u≤c) :
    9*d/2+7*t/4≤9*a/2+7*b/4 ∧ 9*d/2+2*u≤9*a/2+2*c := by grind

theorem costs (s l r k : Rat) :
    let x := s-l
    (s-l)^2/4+r^2/2+k^2/2=(x^2+2*r^2+2*k^2)/4 ∧
    (s-r)^2/4+l^2/2-k^2/2+(s+k)^2/4=
      (4*x^2+3*r^2-5*k^2+2*k*r+4*k*x-4*r*x)/16+(s-(2*x+r-k)/4)^2 := by
  dsimp only
  grind

theorem antipodal (s l r k : Rat) :
    (-s+l)^2/4+(-r)^2/2+(-k)^2/2=(s-l)^2/4+r^2/2+k^2/2 ∧
    (-s+r)^2/4+(-l)^2/2-(-k)^2/2+(-s-k)^2/4=
      (s-r)^2/4+l^2/2-k^2/2+(s+k)^2/4 := by grind

theorem balanceCosts (x r k b s v : Rat)
    (h : (v-(2*x+r-k)/4)^2≤(s-(2*x+r-k)/4)^2) :
    b-(s-r)^2/4-(s-x)^2/2+k^2/2-(s+k)^2/4≤
    b-(v-r)^2/4-(v-x)^2/2+k^2/2-(v+k)^2/4 := by grind

theorem sideStep (n j : Rat) :
    let x := n-12*j
    (7*x^2/48+x/24)-(7*n^2/48+n/24)=7*(x^2-n^2)/48-j/2 ∧
    (7*x^2/48-x/24)-(7*n^2/48-n/24)=7*(x^2-n^2)/48+j/2 := by
  dsimp only
  grind

theorem nonnegative (x : R) : 0≤x*x := by
  by_cases a : 0≤x
  · have := OrderedRing.mul_le_mul_of_nonneg_left a a
    grind
  · have : 0≤-x := by grind
    have := OrderedRing.mul_le_mul_of_nonneg_left this this
    grind

theorem offsetRange (x s l r k u : R) (h : s*s+l*l+r*r+k*k≤u) (v : x=s-l) :
    x*x/2+r*r+k*k≤u := by
  have := nonnegative (s+l)
  rw [v]
  grind

theorem halfFilter (a b w z s l r k u : R)
    (h : (w+z)/2≤(a+b)/2-(s*s+l*l+r*r+k*k)/20)
    (v : u≤(w+z)/2) : (s-l)*(s-l)/2+r*r+k*k≤10*(a+b-2*u) := by
  exact offsetRange _ _ _ _ _ _ (by grind) rfl

theorem bracket (p w b m : R) (h : 1/3≤p) (k : p≤1/2)
    (a : m≤(w+b)/2) (d : m≤(w+2*b)/3) :
    m≤p*w+(1-p)*b := by
  by_cases q : w≤b
  · have := OrderedRing.mul_le_mul_of_nonneg_left k (show 0≤b-w by grind)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤w-b by grind)
    grind

theorem scoreDifference (p w b m u : R)
    (h : 425/1000≤p) (k : p≤426/1000)
    (a : m≤(w+b)/2) (d : m≤(w+2*b)/3)
    (g : p*w+(1-p)*b≤m+1800*u) :
    7*(w-b)≤180000*u ∧ 7*(b-w)≤180000*u := by
  have t := bracket p w b m (by grind) (by grind) a d
  by_cases q : w≤b
  · have := OrderedRing.mul_le_mul_of_nonneg_left k (show 0≤b-w by grind)
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤w-b by grind)
    grind

theorem offsetNorm (p w b m u r : R)
    (h : 425/1000≤p) (k : p≤426/1000)
    (a : m≤(w+b)/2) (d : m≤(w+2*b)/3)
    (g : p*w+(1-p)*b≤m+1800*u-r/1000) :
    r≤1800000*u := by
  have := bracket p w b m (by grind) (by grind) a d
  grind

theorem entries (e w b u : R) (a : 0≤u) (g : 140000000*u≤e)
    (x : 7*(w-b)≤180000*u) (y : 7*(b-w)≤180000*u) :
    20*(w-b)≤e ∧ 20*(b-w)≤e := by grind

end Program
