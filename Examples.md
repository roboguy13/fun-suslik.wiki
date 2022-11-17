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