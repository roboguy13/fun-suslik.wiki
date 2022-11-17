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

# Working examples demonstrating various language features

- `let` binding: [`maximum`](https://github.com/roboguy13/fun-suslik/wiki/Examples#white_check_mark-maximum)
- `if-then-else`: [`maximum`](https://github.com/roboguy13/fun-suslik/wiki/Examples#white_check_mark-maximum)
- Guards: [`filter`](https://github.com/roboguy13/fun-suslik/wiki/Examples#white_check_mark-filter)
- `Ptr` types and `addr`: [`fold`](https://github.com/roboguy13/fun-suslik/wiki/Examples#white_check_mark-eight_pointed_black_star-fold)
- `instantiate`: [`map_sum`](https://github.com/roboguy13/fun-suslik/wiki/Examples#white_check_mark-map_sum)

# Type definitions and layout definitions

```
data List := Nil | Cons Int List;
data Tree := Leaf | Node Int Tree Tree;
data ListOfLists := LNil | LCons List ListOfLists;
data Zipped := ZNil | ZCons Int Int Zipped;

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
  x :-> head, (x+1) :-> tail,
  ListOfListsLayout tail,
  Sll head;

ZippedLayout : Zipped >-> layout[x];
ZippedLayout (ZNil) := emp;
ZippedLayout (ZCons fst snd rest) :=
  x :-> fst,
  (x+1) :-> snd,
  (x+2) :-> rest,
  ZippedLayout rest;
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
    [x, 2] ** x :-> v ** (x + 1) :-> xnxt ** temploc t **
    func f(x, t, ret) **
    fold_sll(init, xnxt, t)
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
|  not (x == 0)  => {
     [x, 2] ** x :-> h ** (x + 1) :-> xnxt ** [y, 2] **
     func f(x, y) ** (y + 1) :-> ynxt **
     sll_map(xnxt, ynxt) }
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
| ((not (__p_x0 == 0)) && (head < 9)) => {
    __p_x0 :-> head ** (__p_x0+1) :-> tail ** [__p_x0,2] **
    filterLt9__rw_Sll__ro_Sll(tail, __r_x) }
| ((not (__p_x0 == 0)) && (not (head < 9))) => {
    __p_x0 :-> head ** (__p_x0+1) :-> tail ** [__p_x0,2] **
    filterLt9__rw_Sll__ro_Sll(tail, __p_x3) **
    __r_x :-> head ** (__r_x+1) :-> __p_x3 ** [__r_x,2] }
}
```

*Reference SuSLik*

```
predicate filter_base2(loc x, loc y){
| y == 0 => {x == 0 ; emp}
| (not (y == 0)) && (vy < 9)   => { [y,2] ** y :-> vy ** (y + 1) :-> ynxt ** filter_base2(x, ynxt)}
| (not (y == 0)) && (not (vy < 9))   => {
     [y, 2] ** y :-> vy ** (y + 1) :-> ynxt **
     [x, 2] ** x :-> vy ** (x + 1) :-> xnxt **
     filter_base2(xnxt, ynxt)}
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
| (not (__p_x0 == 0)) => {
    __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] **
    snoc__rw_Sll__ro_Sll__Int(xs, __p_1, __p_x3) **
    __r_x :-> x ** (__r_x+1) :-> __p_x3 ** [__r_x,2] }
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
| (not (__p_x0 == 0)) => {
    __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] **
    func snoc__rw_Sll__rw_Sll__Int(__p_x1, x, __r_x) **
    reverse__rw_Sll__ro_Sll(xs, __p_x1) **
    temploc __p_x1 }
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

## :white_check_mark: :question: `append`

*fun-SuSLik implementation*

```
%generate append [Sll[readonly], Sll[readonly]] Sll

append : List -> List -> List;
append (Nil) ys := ys;
append (Cons x xs) ys := instantiate [Ptr Int, Sll[mutable]] Sll cons (addr x) (append xs ys);
```

*Generated SuSLik*

```
predicate append__rw_Sll__ro_Sll__ro_Sll(loc __p_x0, loc __p_x1, loc __r_x) {
| (__p_x0 == 0) => { func Sll__copy(__p_x1, __r_x) }
| (not (__p_x0 == 0)) => {
     __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] **
     func cons__rw_Sll__Ptr_Int__rw_Sll(__p_x0, __p_x2, __r_x) **
     append__rw_Sll__ro_Sll__ro_Sll(xs, __p_x1, __p_x2) **
     temploc __p_x2 }
}
```

*Reference SuSLik*

```
predicate append(loc x1, loc x2, loc ret){
| x1 == 0 => {sll_c(x2) ** func sll_copy(x2, ret)}
| not (x1 == 0) => {
    [x1, 2] ** x1 :-> v ** x1 + 1 :-> x1nxt **
    temploc t ** append(x1nxt, x2, t) **
    func cons(x1, t, ret)
    
}
}
```

## :x: `zip`

*fun-SuSLik implementation*

```
%generate zip [Sll[readonly], Sll[readonly]] ZippedLayout

zip : List -> Zipped;
zip (Nil) ys := ZNil;
zip xs (Nil) := ZNil;
zip (Cons x xs) (Cons y ys) := ZCons x y (zip xs ys);
```

*Generated SuSLik*

```
predicate zip__rw_ZippedLayout__ro_Sll__ro_Sll(loc __p_x0, loc __p_x1, loc __r_x) {
| (__p_x0 == 0) => { __r_x == 0 ; emp }
| (__p_x1 == 0) => { __r_x == 0 ; emp }
| ((not (__p_x0 == 0)) && (not (__p_x1 == 0))) => {
     __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] **
     __p_x1 :-> y ** (__p_x1+1) :-> ys ** [__p_x1,2] **
     zip__rw_ZippedLayout__ro_Sll__ro_Sll(xs, ys, __p_x2) **
     __r_x :-> x ** (__r_x+1) :-> y ** (__r_x+2) :-> __p_x2 ** [__r_x,3] }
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
   __r_x == __p_2
     ;
   __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] **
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

# :white_check_mark: `maximum`

*fun-SuSLik implementation*

```
%generate maximum [Sll[readonly]] Int

maximum : List -> Int;
maximum (Nil) := 0;
maximum (Cons x xs) :=
  let i := maximum xs
  in
  if i < x
    then x
    else i;
```

*Generated SuSLik*

```
predicate maximum__Int__ro_Sll(loc __p_x0, int __r) {
| (__p_x0 == 0) => { __r == 0 ; emp }
| (not (__p_x0 == 0)) => {
      i == __p_1 && __r == ((i < x) ? x : i) && __temp_0 == __p_1
        ;
      __p_x0 :-> x ** (__p_x0+1) :-> xs ** [__p_x0,2] **
      maximum__Int__ro_Sll(xs, __temp_0) }
}
```

*Reference SuSLik*

```
predicate maximum(loc x, int ret) {
| x == null => {ret == -1; emp}
| not (x == null) => {
    ret == (ret0 <= v ? v : ret0);
    [x, 2] ** x :-> v ** x + 1 :-> xnxt **
    maximum(xnxt, ret0)
}
}
```

## :x: :eight_pointed_black_star: `scanr`

*fun-SuSLik implementation*

```
%generate scanr[Int, Sll[readonly]] Sll

scanr : Int -> List -> List;
scanr z (Nil) := Cons z (Nil);
scanr z (Cons x xs) :=
  let xs2 := scanr z xs
  in
  let x2 := instantiate [Int, Int] Int f x (instantiate [Sll[mutable]] Int head xs2)
  in
  Cons x2 xs2;
```

*Generated SuSLik*

```
predicate scanr__rw_Sll__Int__ro_Sll(int __p_0, loc __p_x1, loc __r_x) {
| (__p_x1 == 0) => { __r_x :-> __p_0 ** (__r_x+1) :-> 0 ** [__r_x,2] }
| (not (__p_x1 == 0)) => {
    xs2 == __p_x3 && x2 == __p_7
      ;
    __p_x1 :-> x ** (__p_x1+1) :-> xs ** [__p_x1,2] **
    scanr__rw_Sll__Int__ro_Sll(__p_0, xs, __p_x3) **
    func f__Int__Int__Int(x, __p_8, __p_7) **
    func head__Int__rw_Sll(__p_x3, __p_8) **
    __r_x :-> x2 ** (__r_x+1) :-> __p_x3 ** [__r_x,2] }
}
```

*Reference SuSLik (specifically uses `(+)` instead of `f`)*

```
predicate scanr_sum(int init, int tmp, loc x, loc ret){
|  x == 0 => {init == tmp ; [ret, 2] **  ret :-> init ** ret + 1 :-> 0}
|  not (x == 0) => { tmp == v + tmp0;
    [x, 2] ** x :-> v ** (x + 1) :-> xnxt **
    [ret, 2] ** ret :-> tmp ** ret + 1 :-> retnxt ** scanr_sum(init, tmp0, xnxt, retnxt)
}
}
```

## :x: `self_append`

*fun-SuSLik implementation*

```
%generate selfAppend[Sll[readonly]] Sll

selfAppend : List -> List;
selfAppend xs :=
  instantiate [Sll[readonly], Sll[readonly]] Sll append xs xs;
```

*Generated SuSLik*

```
predicate selfAppend__rw_Sll__ro_Sll(loc __p_x0, loc __r_x) {
| true => { func append__rw_Sll__ro_Sll__ro_Sll(__p_x0, __p_x0, __r_x) }
}
```

## :x: `take`

*fun-SuSLik implementation*

```
%generate take [Int, Sll[readonly]] Sll

take : Int -> List -> List;
take i (Nil) := Nil;
take i (Cons head tail)
  | i == 0 := Nil;
  | not (i == 0) := Cons head (take (i - 1) tail);
```

*Generated SuSLik*

```
predicate take__rw_Sll__Int__ro_Sll(int __p_0, loc __p_x1, loc __r_x) {
| (__p_x1 == 0) => { __r_x == 0 ; emp }
| ((not (__p_x1 == 0)) && (__p_0 == 0)) => { __r_x == 0 ; ro_Sll(__p_x1) }
| ((not (__p_x1 == 0)) && (not (__p_0 == 0))) => {
     __p_x1 :-> head ** (__p_x1+1) :-> tail ** [__p_x1,2] **
     take__rw_Sll__Int__ro_Sll((__p_0 - 1), tail, __p_x2) **
     __r_x :-> head ** (__r_x+1) :-> __p_x2 ** [__r_x,2] }
}
```

*Reference SuSLik (note: this might need some changes)*

```
predicate take(loc x, int n, int ret){
| true => {
    temploc t ** func number(n, t) ** func take_helper(x, t, ret)
}
}


predicate take_helper(loc x, loc helper, int ret){
| x == 0 => { ret == 0; sll_c(helper)}
| not (x == 0) && helper == 0 => { ret == v;
    [x, 2] ** x :-> v ** x + 1 :-> xnxt ** sll_c(xnxt)
}
| not (x == 0) && not (helper == 0) => {
    [x, 2] ** x :-> v ** x + 1 :-> xnxt ** 
    [helper, 2] ** helper :-> vv ** helper + 1 :-> helpernxt **
    take_helper(xnxt, helpernxt, ret)
}
}
```

## :x: `replicate`

*fun-SuSLik implementation*

```
%generate replicate [Int, Int] Sll

replicate : Int -> Int -> List;
replicate n i
  | n == 0 := Nil;
  | not (n == 0) := Cons i (replicate (n - 1) i);
```

*Generated SuSLik*

```
predicate replicate__rw_Sll__Int__Int(int __p_0, int __p_1, loc __r_x) {
| (__p_0 == 0) => { __r_x == 0 ; emp }
| (not (__p_0 == 0)) => {
    replicate__rw_Sll__Int__Int((__p_0 - 1), __p_1, __p_x2) **
    __r_x :-> __p_1 ** (__r_x+1) :-> __p_x2 ** [__r_x,2] }
}
```

*Reference SuSLik (note: this uses a unary encoding for numbers)*

```
predicate replicate_helper(int n, loc helper, loc ret){
| helper == 0 => {ret == 0 ; emp}
| not (helper == 0) => {
    [helper, 2] ** helper :-> vv ** helper + 1 :-> helpernxt **
    [ret, 2] ** ret :-> n ** ret + 1 :-> retnxt **
    replicate_helper(n, helpernxt, retnxt)
}
}
```

## :x: :eight_pointed_black_star: `fold_map`

*fun-SuSLik implementation*

```
%generate foldMap[Int, Sll[mutable]] Int

foldMap : Int -> List -> Int;
foldMap z (Nil) := z;
foldMap z (Cons x xs) :=
  instantiate [Int, Sll[mutable]] Int fold_List
     z
     (instantiate [Sll[readonly]] Sll map (lower Sll[readonly] (Cons x xs)));
```

*Generated SuSLik*

```
predicate foldMap__Int__Int__rw_Sll(int __p_0, loc __p_x1, int __r) {
| (__p_x1 == 0) => { __r == __p_0 ; emp }
| (not (__p_x1 == 0)) => {
     __p_x1 :-> x ** (__p_x1+1) :-> xs ** [__p_x1,2] **
     func fold_List__Int__Int__rw_Sll(__p_0, __p_x2, __r) **
     func map__rw_Sll__ro_Sll(__p_x2, __p_x2) **
     __p_x2 :-> x ** (__p_x2+1) :-> xs ** [__p_x2,2] ** temploc __p_x2 }
}
```

## :x: `subseqs`

Currently unimplemented. A good implementation will require higher-order functions, which are currently unimplemented in the translation.

## :white_check_mark: `map_sum`

*fun-SuSLik implementation*

```
%generate map_sum [ListOfListsLayout[readonly]] Sll

map_sum : ListOfLists -> List;
map_sum (LNil) := Nil;
map_sum (LCons xs xss) := Cons (instantiate [Sll[readonly]] Int sum xs) (map_sum xss);
```

*Generated SuSLik*

```
predicate map_sum__rw_Sll__ro_ListOfListsLayout(loc __p_x0, loc __r_x) {
| (__p_x0 == 0) => { __r_x == 0 ; emp }
| (not (__p_x0 == 0)) => {
     __r_x == __p_1
       ;
     __p_x0 :-> xs ** (__p_x0+1) :-> xss ** ro_Sll(xs) ** [__p_x0,2] **
     func sum__Int__ro_Sll(xs, __p_1) **
     map_sum__rw_Sll__ro_ListOfListsLayout(xss, __p_x4) **
     (__r_x+1) :-> __p_x4 ** [__r_x,2] }
}
```

*Reference SuSLik*

```
predicate map_sum(loc x, loc y) {
|  x == 0        => { y == 0 ; emp }
|  not (x == 0)  => {
    [x, 2] ** x :-> h ** (x + 1) :-> xnxt ** sll_c(h) **
    [y, 2] ** func sum(x, y) ** (y + 1) :-> ynxt
    ** map_sum(xnxt, ynxt) }
}
```

## :white_check_mark: `left_list`

*fun-SuSLik implementation*

```
%generate leftList [TreeLayout[readonly]] Sll

leftList : Tree -> List;
leftList (Leaf) := Nil;
leftList (Node a b c) := Cons a (leftList b);
```

*Generated SuSLik*

```
predicate leftList__rw_Sll__ro_TreeLayout(loc __p_x0, loc __r_x) {
| (__p_x0 == 0) => { __r_x == 0 ; emp }
| (not (__p_x0 == 0)) => {
   __p_x0 :-> a ** (__p_x0+1) :-> b ** (__p_x0+2) :-> c ** [__p_x0,3] **
   leftList__rw_Sll__ro_TreeLayout(b, __p_x1) **
   __r_x :-> a ** (__r_x+1) :-> __p_x1 ** [__r_x,2] }
}
```

*Reference SuSLik*

```
predicate left_tree(loc x, loc y){
|  x == 0        => { emp }
|  not (x == 0)  => {
    [x, 3] ** x :=> v ** x + 1 :=> l ** x + 2 :=> r ** tree_c(r) **
    [y, 2] ** y :-> v ** y + 1 :-> ynxt ** left_tree(l, ynxt)
}
}
```

## :white_check_mark: `sum`

*fun-SuSLik implementation*

```
%generate sum [Sll[readonly]] Int

sum : List -> Int;
sum (Nil) := 0;
sum (Cons head tail) := head + (sum tail);
```

*Generated SuSLik*

```
predicate sum__Int__ro_Sll(loc __p_x0, int __r) {
| (__p_x0 == 0) => { __r == 0 ; emp }
| (not (__p_x0 == 0)) => {
    __r == (head + __p_1) && __temp_0 == __p_1
      ;
    __p_x0 :-> head ** (__p_x0+1) :-> tail ** [__p_x0,2] **
    sum__Int__ro_Sll(tail, __temp_0) }
}
```

*Reference SuSLik*

```
predicate sum(loc l, int output){
| l == null => {output == 0; emp}
| l != null => {output == output1 + v; [l, 2] ** l :-> v ** l + 1 :-> lnxt ** sum(lnxt,
output1)}
}
```