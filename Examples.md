# Examples

:eight_pointed_black_star: = Needs support for high-order functions

| Name | Status
| --- | --- |
| `cons` | :white_check_mark:
| `car` | :question:
| `singleton` | :white_check_mark:
| `fold` | :white_check_mark: :eight_pointed_black_star:
| `map` | :white_check_mark: :eight_pointed_black_star:
| `filter` | :white_check_mark:
| `snoc` | :white_check_mark:
| `reverse` | :x:
| `append` | :white_check_mark: :question:
| `zip` | :x:
| `zipWith` | :white_check_mark: :eight_pointed_black_star:
| `maximum` | :white_check_mark:
| `scanr` | :x: :eight_pointed_black_star:
| `self_append` | :x:
| `take` | :x:
| `replicate` | :x:
| `fold_map` | :x: :eight_pointed_black_star:
| `subseqs` | :x:
| `map_sum` | :white_check_mark:
| `left_list` | :white_check_mark:
| `sum` | :white_check_mark:

# Type definitions and layout definitions

```
data List := Nil | Cons Int List;
data Tree := Leaf | Node Int Tree Tree;
data ListOfLists := LNil | LCons List ListOfLists;

Sll : List >-> layout[x];
Sll (Nil) := emp;
Sll (Cons head tail) := x :-> head, (x+1) :-> tail, Sll tail;

TreeLayout : Tree >-> layout[x];
TreeLayout (Leaf) := emp;
TreeLayout (Node payload left right) :=
  x :-> payload,
  (x+1) :-> left,
  (x+2) :-> right,
  TreeLayout left,
  TreeLayout right;

ListOfListsLayout : ListOfLists >-> layout[x];
ListOfListsLayout (LNil) := emp;
ListOfListsLayout (LCons head tail) :=
  x :-> head, (x+1) :-> tail, ListOfListsLayout tail,
  Sll head;
```

# Example Translation Details

## :white_check_mark: `cons`

*fun-SuSLik implementation*

```
%generate cons [Int, Sll[readonly]] Sll

cons : Int -> List -> List;
cons x xs := Cons x xs;
```

*Generated SuSLik*

```
predicate cons__rw_Sll__Int__ro_Sll(int __p_0, loc __p_x1, loc __r_x) {
| true => { __r_x :-> __p_0 ** (__r_x+1) :-> __p_x1 ** [__r_x,2] }
}
```

*Reference SuSLik*

```
predicate cons(int v, loc x, loc ret) {
| true => {[ret, 2] ** ret :-> v ** func cp(x, ret) + 1 ** sll_c(x)}
}
```

## :question: `car`

*fun-SuSLik implementation*

```
%generate car [Sll[readonly]] Int

car : List -> Int;
car (Nil) := 0;
car (Cons x xs) := x;
```

*Generated SuSLik*

```
predicate car__Int__ro_Sll(loc __p_x0, int __r) {
| (__p_x0 == 0) => { __r == 0 ; emp }
| (not (__p_x0 == 0)) => {
    __r == x ; __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] }
}
```

## :white_check_mark: `singleton`

*fun-SuSLik implementation*

```
%generate singleton [Int] Sll

singleton : Int -> List;
singleton x := Cons x (Nil);
```

*Generated SuSLik*

```
predicate singleton__rw_Sll__Int(int __p_0, loc __r_x) {
| true => { __r_x :-> __p_0 ** (__r_x+1) :-> 0 ** [__r_x,2] }
}
```

*Reference SuSLik*

```
predicate singleton_list(int n, loc x) {
| true => { [x, 2] ** x :-> n ** (x+1) :-> 0 }
}
```

##  :white_check_mark: :eight_pointed_black_star: `fold`

*fun-SuSLik implementation*

```
%generate fold_List [Int, Sll[readonly]] (Ptr Int)

fold_List : Int -> List -> Ptr Int;
fold_List z (Nil) := z;
fold_List z (Cons x xs) := instantiate [Ptr Int, Ptr Int] (Ptr Int) f (addr x) (fold_List z xs);
```

*Generated SuSLik*

```
predicate fold_List__Ptr_Int__Int__ro_Sll(int __p_0, loc __p_x1, loc __r) {
| (__p_x1 == 0) => { __r :-> __p_0 }
| (not (__p_x1 == 0)) => {
  __p_x1 :-> x ** (__p_x1+1) :-> xs ** [__p_x1,2] **
  func f__Ptr_Int__Ptr_Int__Ptr_Int(__p_x1, __p_2, __r) **
  fold_List__Ptr_Int__Int__ro_Sll(__p_0, xs, __p_2)
  ** temploc __p_2 }
}
```

*Reference SuSLik*

```
predicate fold_sll(int init, loc x, loc ret){
|  x == 0 => { func sll_copy(init, ret)}
|  not (x == 0) => {
    [x, 2] ** x :-> v ** (x + 1) :-> xnxt ** temploc t ** func f(x, t, ret) ** fold_sll(init, xnxt, t)
}
}
```

## :white_check_mark: :eight_pointed_black_star: `map`

*fun-SuSLik implementation*

```
%generate map [Sll[readonly]] Sll

map : List -> List;
map (Nil) := Nil;
map (Cons x xs) := Cons (instantiate [Int] Int f x) (map xs);
```

*Generated SuSLik*

```
predicate map__rw_Sll__ro_Sll(loc __p_x0, loc __r_x) {
| (__p_x0 == 0) => { __r_x == 0 ; emp }
| (not (__p_x0 == 0)) => {
    __r_x == __p_1 ; __p_x0 :-> x ** (__p_x0+1) :-> xs **
    [__p_x0,2] ** func f__Int__Int(x, __p_1) **
    map__rw_Sll__ro_Sll(xs, __p_x3) ** (__r_x+1) :-> __p_x3 ** [__r_x,2] }
}
```

*Reference SuSLik*

```
predicate sll_map(loc x, loc y) {
|  x == 0        => { y == 0 ; emp}
|  not (x == 0)  => { [x, 2] ** x :-> h ** (x + 1) :-> xnxt ** [y, 2] ** func f(x, y) ** (y + 1) :-> ynxt ** sll_map(xnxt, ynxt) }
}
```

## :white_check_mark: `filter`

*fun-SuSLik implementation*

```
%generate filterLt9 [Sll[readonly]] Sll

filterLt9 : List -> List;
filterLt9 (Nil) := Nil;
filterLt9 (Cons head tail)
  | head < 9       := filterLt9 tail;
  | not (head < 9) := Cons head (filterLt9 tail);
```

*Generated SuSLik*

```
predicate filterLt9__rw_Sll__ro_Sll(loc __p_x0, loc __r_x) {
| (__p_x0 == 0) => { __r_x == 0 ; emp }
| ((not (__p_x0 == 0)) && (head < 9)) => { __p_x0 :-> head ** (__p_x0+1) :-> tail ** [__p_x0,2] ** filterLt9__rw_Sll__ro_Sll(tail, __r_x) }
| ((not (__p_x0 == 0)) && (not (head < 9))) => { __p_x0 :-> head ** (__p_x0+1) :-> tail ** [__p_x0,2] ** filterLt9__rw_Sll__ro_Sll(tail, __p_x3) ** __r_x :-> head ** (__r_x+1) :-> __p_x3 ** [__r_x,2] }
}
```

*Reference SuSLik*

```
predicate filter_base2(loc x, loc y){
| y == 0 => {x == 0 ; emp}
| (not (y == 0)) && (vy < 9)   => { [y,2] ** y :-> vy ** (y + 1) :-> ynxt ** filter_base2(x, ynxt)}
| (not (y == 0)) && (not (vy < 9))   => { [y,2] ** y :-> vy ** (y + 1) :-> ynxt ** [x, 2] ** x :-> vy ** (x + 1) :-> xnxt ** filter_base2(xnxt, ynxt)}
}
```

## :white_check_mark: `snoc`

*fun-SuSLik implementation*

```
%generate snoc [Sll[readonly], Int] Sll

snoc : List -> Int -> List;
snoc (Nil) i := Cons i (Nil);
snoc (Cons x xs) i := Cons x (snoc xs i);
```

*Generated SuSLik*

```
predicate snoc__rw_Sll__ro_Sll__Int(loc __p_x0, int __p_1, loc __r_x) {
| (__p_x0 == 0) => { __r_x :-> __p_1 ** (__r_x+1) :-> 0 ** [__r_x,2] }
| (not (__p_x0 == 0)) => { __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] ** snoc__rw_Sll__ro_Sll__Int(xs, __p_1, __p_x3) ** __r_x :-> x ** (__r_x+1) :-> __p_x3 ** [__r_x,2] }
}
```

## :x: `reverse`

*fun-SuSLik implementation*

```
%generate reverse [Sll[readonly]] Sll

reverse : List -> List;
reverse (Nil) := Nil;
reverse (Cons x xs) := instantiate [Sll[mutable], Int] Sll snoc (reverse xs) x;
```

*Generated SuSLik*

```
predicate reverse__rw_Sll__ro_Sll(loc __p_x0, loc __r_x) {
| (__p_x0 == 0) => { __r_x == 0 ; emp }
| (not (__p_x0 == 0)) => { __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] ** func snoc__rw_Sll__rw_Sll__Int(__p_x1, x, __r_x) ** reverse__rw_Sll__ro_Sll(xs, __p_x1) ** temploc __p_x1 }
}
```

*Reference SuSLik (may not fully work yet)*

```
predicate reverse(int init, loc x, loc ret){
|  x == 0 => { ret :-> init}
|  not (x == 0) => {
    [x, 2] ** x :-> v ** (x + 1) :-> xnxt ** temploc t ** reverse(init, xnxt, t) ** func tail(t, x, ret)
}
}

predicate tail(loc x, int v, loc ret){
| x == null => {[ret, 2] ** ret :-> v ** ret + 1 :-> 0}
| not (x == null) => {
    [x, 2] ** x :-> v ** x+1 :-> xnxt **
    [ret, 2] ** ret :-> v ** ret+1 :-> retnxt **
    tail(xnxt, v, retnxt)
}
}
```

## :white_check_mark: :eight_pointed_black_star: `zipWith`

*fun-SuSLik implementation*

```
%generate zipWith [Sll[readonly], Sll[readonly]] Sll

zipWith : List -> List -> List;
zipWith (Nil) (Nil) := Nil;
zipWith (Nil) (Cons y ys) := Nil;
zipWith (Cons x xs) (Nil) := Nil;
zipWith (Cons x xs) (Cons y ys) := Cons (instantiate [Int, Int] Int f x y) (zipWith xs ys);
```

*Generated SuSLik*

```
predicate zipWith__rw_Sll__ro_Sll__ro_Sll(loc __p_x0, loc __p_x1, loc __r_x) {
| ((__p_x0 == 0) && (__p_x1 == 0)) => { __r_x == 0 ; emp }
| ((__p_x0 == 0) && (not (__p_x1 == 0))) => { __r_x == 0 ; ro_Sll(__p_x1) }
| ((__p_x1 == 0) && (not (__p_x0 == 0))) => { __r_x == 0 ; ro_Sll(__p_x0) }
| ((not (__p_x0 == 0)) && (not (__p_x1 == 0))) => {
   __r_x == __p_2 ; __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] **
   __p_x1 :-> y ** (__p_x1+1) :-> ys ** [__p_x1,2] **
   func f__Int__Int__Int(x, y, __p_2) **
   zipWith__rw_Sll__ro_Sll__ro_Sll(xs, ys, __p_x5) **
   (__r_x+1) :-> __p_x5 ** [__r_x,2] }
}
```

*Reference SuSLik*

```
predicate zip_withf(loc x, loc y, loc r) {
| x == 0 && y == 0 => { r == null ; emp }
| y == 0 && not (x == 0) => { r == null ; sll_c(x) }
| x == 0 && not (y == 0) => { r == null ; sll_c(y) }
| (not (x == 0)) && (not (y == 0)) => {
    [x, 2] ** x :-> a ** (x+1) :-> nxtX **
    [y, 2] ** y :-> b ** (y+1) :-> nxtY **
    [r, 2] ** func f(x, y, r) ** (r+1) :-> nxtR ** zip_withf(nxtX, nxtY, nxtR)
  }
}
```