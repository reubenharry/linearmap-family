

> Easier would be if all the spaces are the same; we could have a tensor power

Yeah, I also figured it wasn't worth thinking about tricky dependent types yet, and as in happens, a matrix product state generally does have this property. I'll summarize what I'm trying in case it's of interest:

<img width="589" alt="Image" src="https://github.com/user-attachments/assets/04ccc3f1-85a1-4647-afeb-876c915aea2d" />

Here, the left hand side is a tensor power (i.e. all the spaces are the same, let's say of dimension `p`). It would correspond to a type like: 

```hs
fullTensor :: (V p) ⨶ 6
```

The right is a different representation, where each circle is a tensor, and where the horizontal lines correspond to spaces of dimension `b`. One could have a representation of this like:

```hs
data MPS :: Nat -> * -> * -> * where
    MPS :: (vp +> vb) -> (vp +> vb) -> V i (vb +> (vp +> vb))  -> MPS (i+2) p b
```

or something similar. Then what I'm trying to work up to writing are two functions with signatures something like:

```hs
toMPS :: MPS vp vb n -> vp ⨶ n
fromMPS :: Sing b -> vp ⨶ n -> MPS vp (V b) n
```

(being pretty careless here about typeclasses, correct use of the dependent types, etc). `toMPS` would simply express the matrix product state (MPS) as a tensor product, and `fromMPS` would implement a very standard algorithm for converting an arbitrary tensor product state into an MPS (with internal dimension set to some `b`). This works by basically doing SVD iteratively, so working on how to do SVD in this library is another subtask.


