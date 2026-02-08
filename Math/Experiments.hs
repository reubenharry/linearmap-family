{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE DataKinds, KindSignatures, TypeFamilies, TypeOperators #-}
{-# LANGUAGE GADTs          #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE TypeInType #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE AllowAmbiguousTypes #-}

module Math.Experiments where

import Math.LinearMap.Category
import Linear hiding ((*^), (^+^), adjoint)
import Linear.V
import Control.Arrow.Constrained (EnhancedCat(arr), Morphism (..))
import Data.Complex (Complex)
import qualified "constrained-categories" Control.Category.Constrained as C
import Data.Basis (HasBasis(decompose, decompose', Basis, basisValue))
import "constrained-categories" Control.Category.Constrained
import qualified "linear-smc" Control.Category.Constrained as LSC
import Math.VectorSpace.ZeroDimensional
import Data.Coerce (coerce)
import Data.Complex (Complex(..))
import GHC.TypeLits
import Control.Lens
import Data.Kind (Type)
import Data.Type.Natural (SNat(Succ))
import GHC.Generics (Generic)
import Prelude hiding ((.))
import Test.QuickCheck.Arbitrary (arbitrary)
import Test.QuickCheck (Gen, generate)
import qualified Data.Vector as V
import Data.Maybe (fromMaybe)
import Data.Data (Proxy(..))
import qualified Control.Functor.Constrained as FC
import Math.VectorSpace.Docile (SubBasis(V0Basis))
import Prelude.Singletons (Sing)
-- Add the necessary imports for singletons
import Data.Singletons (SingI, sing, withSingI, fromSing)
import GHC.TypeLits.Singletons (SNat(..), withKnownNat)
import Data.Singletons (demote)

foo :: LinearFunction D (V2 D) (V2 D)
foo = arr $ LinearMap $ V2 (V2 1 1) (V2 1 2)

-- bar :: [[Eigenvector (V2 D)]]
bar = mapM_ 
    print (take 3 $ constructEigenSystem euclideanNorm 1e-3 foo [V2 1 0]) 

a :: Tensor D (V2 D) (V2 D)
a = zeroTensor

type D =  Double

-- bar :: CD
-- bar = (4:: CD) + 0

b :: Tensor D (V2 D) ( (V3 (D)))
b = tensorProducts [(V2 0 1, V3 1 0 0)]

c :: LinearMap  D (V2 D) (V3 D)
c = LinearMap $  getTensorProduct b

d :: V2 D +> DualVector (V3 D )
d = undefined

-- d :: LinearFunction CD (V2 CD) (V3 CD)
-- d = arr c 

type BondDimension = V3
type PhysicalDimension = V2

t1 :: PhysicalDimension D ⊗ BondDimension D
t1 = Tensor $ V2 (V3 1 1 1) (V3 1 1 1)

ta = t1 ^+^ t1


t1' :: PhysicalDimension (Complex D) +> BondDimension (Complex D)
t1' = undefined

-- fmapT :: (Scalar v ~ D, TensorSpace v, TensorSpace w, TensorSpace x) => (v -> x) -> Tensor D w v -> Tensor D w x
-- fmapT :: (Scalar v ~ D, TensorSpace v) => (BondDimension D -> v) -> Tensor D (PhysicalDimension D) v -> Tensor D (PhysicalDimension D) v
-- fmapT f t = getLinearFunction ((getLinearFunction fmapTensor) (lfun f) ) t1

-- bazbar = fmapT Prelude.id t1

t2 :: PhysicalDimension D ⊗ (BondDimension D ⊗ BondDimension D)
t2 = undefined

t2' :: (PhysicalDimension D ⊗ BondDimension D) ⊗ BondDimension D
t2' = coerce t2

t3 :: DualVector (PhysicalDimension D ⊗ BondDimension D)
t3 = undefined

-- bb :: (V3 D) +> (V2 D)
-- bb = Math.LinearMap.Category.adjoint d

-- t4 :: BondDimension D ⊗ BondDimension D
-- t4 = undefined

-- t5 :: Tensor Float (PhysicalDimension D) (BondDimension D)
-- t5 = t4 C.. t1

-- t6 :: PhysicalDimension D +> BondDimension D
-- t6 = arr t1 

-- t7 :: (BondDimension D) ⊗ PhysicalDimension D
-- t7 = arr $ getLinearFunction adjoint $ arr t1

-- t7' :: BondDimension (Complex D) +> PhysicalDimension (Complex D)
-- t7' = getLinearFunction adjoint t1'

-- t8 :: Tensor Float (PhysicalDimension D) (PhysicalDimension D)
-- t8 = t7 C.. t1

-- t8' = t1' C.. t7'

-- -- main :: IO ()
-- -- main = print $ getLinearFunction d (V2 0 1)


mps1 :: PhysicalDimension D ⊗ BondDimension D
mps1 = Tensor $ V2 (V3 0 1 0 ) (V3 0 0 0 )

baz :: [((E V2, E V3), D)]
baz = decompose mps1

mps1' :: PhysicalDimension D +> BondDimension D
mps1' = coerce mps1

toMap :: (TensorSpace a, TensorSpace b) => (Tensor D (DualVector b) a) -> (b +> a)
toMap = coerce







testComplex ::  DualVector (PhysicalDimension (Complex D))
testComplex = V2 (1 :+ 0) (0 :+ 0)

mps2 :: BondDimension D ⊗ (PhysicalDimension D ⊗ BondDimension D)
mps2 = undefined

mps2' :: BondDimension D +> (PhysicalDimension D ⊗ BondDimension D)
mps2' = coerce mps2

contraction1 :: (PhysicalDimension D ⊗ PhysicalDimension D) ⊗ BondDimension D
contraction1 = coerce ( mps2' C.. mps1')

contraction1' :: (PhysicalDimension D ⊗ PhysicalDimension D) +> BondDimension D
contraction1' = coerce contraction1

mps3 :: BondDimension D ⊗ (PhysicalDimension D ⊗ BondDimension D)
mps3 = mps2

mps3' :: BondDimension D  +> (PhysicalDimension D ⊗ BondDimension D)
-- mps3' = coerce $ getLinearFunction transposeTensor mps3
mps3' = coerce mps3

contraction2 :: (PhysicalDimension D ⊗ PhysicalDimension D) ⊗ (PhysicalDimension D ⊗ BondDimension D)
contraction2 = coerce ( mps3' C.. contraction1')

type VP = V2 D
type VB = V3 D

data MPS :: * -> Nat -> * -> * -> * where
    MPS :: (LinearMap s p b) -> (LinearMap s b p) -> V i (LinearMap s p (LinearMap s b b))  -> MPS s i p b

-- deriving instance Generic (MPS 2 VP VP)

instance forall i a b. (LinearSpace a, LinearSpace b, Scalar a ~ Scalar b, Scalar a ~ Double, KnownNat i) => AdditiveGroup (MPS Double i a b) where
    zeroV = MPS zeroV zeroV (fromMaybe undefined (fromVector $ V.replicate (reflectDim @i Proxy) zeroV))
    -- zeroV = MPS zeroV zeroV (toV undefined)
    MPS a b ls ^+^ MPS c d _ = MPS (a ^+^ c) (b ^+^ d) ls
    negateV (MPS a b c) = MPS (negateV a) b c
    -- zeroV = MPS zeroV zeroV (toV V0)
    -- (MPS l1 r1 m1) ^+^ (MPS l2 r2 m2) = MPS (l1 ^+^ l2) (r1 ^+^ r2) (m1 ^+^ m2)
    -- negateV (MPS l r m) = MPS (negateV l) (negateV r) (negateV m)
--     type Scalar (MPS 2 a b) = D

instance (LinearSpace a, LinearSpace b, Scalar a ~ Scalar b, Scalar a ~ Double, KnownNat i) => VectorSpace (MPS Double i a b) where
    type Scalar (MPS Double i a b) = Double -- Scalar (MultiTensor Double a 2)
    s *^ (MPS a b c) = MPS (s *^ a) b c
    -- type Scalar (MPS 2 a b) = D
    -- type Basis (MPS 2 a b) = V 2 (E (a +> b))
    -- decompose' (MPS leftEnd rightEnd _) (E _1, E _3) = (leftEnd, rightEnd)

-- alim :: Basis (Tensor D (V2 D) (V3 D))
-- alim = True
g :: (LinearSpace a, LinearSpace b, Scalar a ~ Double, Scalar b ~ Double) => LinearMap Double a b -> LinearMap Double b a -> LinearMap Double a a
g a b = b C.. a

fromBilinear :: Bilinear a b c -> a -> b -> c
fromBilinear bilin a = getLinearFunction (getLinearFunction bilin a)

instance HasBasis (MPS Double 0 VP VB) where
    type Basis (MPS Double 0 VP VB) = Basis (MultiTensor Double VP 2)
    -- type Basis (MPS 2 a b) = V 2 (E (a +> b))
    -- type Basis (MPS i a b) = V i (E (a +> b))
    
    decompose' :: MPS Double 0 VP VB -> Basis (MPS Double 0 VP VB) -> Scalar (MPS Double 0 VP VB)
    decompose' = decompose' . fromMPS
    decompose = undefined
    basisValue = undefined
    -- decompose' (MPS leftEnd rightEnd middles) (E _1, E _3) = (leftEnd, rightEnd, middles)


fg :: Tensor D (V2 D) (V3 D)
fg = undefined

check = decompose' fg

applyF :: (LinearSpace v, TensorSpace w, Scalar v ~ Scalar w) => LinearMap (Scalar v) v w -> v -> w
applyF = fromBilinear applyLinear


type GroupR = ConstrainedCategory (->) IsR
instance IsR Double

class IsR a where
    -- scale :: a

-- instance IsR Float
    -- scale = 1















data Sym a b = Up | Down



instance Category Sym where
    type Object Sym obj = ()
    id = Up
    Up . Up = Up
    Down . Down = Up
    Up . Down = Down
    Down . Up = Down

-- data FV2 a = V2 a

instance FC.Functor V2 Sym (LinearMap Double) where
    fmap :: (Scalar a ~ Double, Object Sym a, Object (LinearMap (Scalar a)) (V2 a), Object Sym b, Object (LinearMap (Scalar b)) (V2 b), a ~ b) => Sym a b -> LinearMap (Scalar a) (V2 a) (V2 b)
    fmap Up = C.id
    fmap Down = lfun negate


-- instance FC.Functor V2 GroupR (LinearMap Double) where
--     fmap :: (Scalar a ~ Double, Object GroupR a, Object (LinearMap (Scalar a)) (V2 a), Object GroupR b, Object (LinearMap (Scalar b)) (V2 b), a ~ b) => GroupR a b -> LinearMap (Scalar a) (V2 a) (V2 b)
--     fmap (ConstrainedMorphism x) = lfun $ fmap x

type NAT k1 k2 f g = forall a. (Object k1 a, Object k2 (f a), Object k2 (g a), FC.Functor f k1 k2, FC.Functor g k1 k2) =>  k2 (f a) (g a)

intertwiner :: NAT Sym (LinearMap Double) V2 V2
intertwiner = coerce (Tensor (V2 (V2 1 1) (V2 1 1)) :: Tensor Double (V2 Double) (V2 Double))

checkCommute :: Bool
checkCommute = FC.fmap groupElement' . intertwiner == intertwiner . FC.fmap groupElement'

groupElement :: GroupR Double Double
groupElement = ConstrainedMorphism (*2)

groupElement' :: Sym a b
groupElement' = Up

-- ftest :: LinearMap Double (V2 ( Double)) (V2 ( Double))
-- ftest = FC.fmap groupElement
ftest :: LinearMap Double (V2 ( Double)) (V2 ( Double))
ftest = FC.fmap groupElement'


type GG a b = a +> b

rep :: NAT GroupR (LinearMap Double) V2 V3
rep = lfun $ const 0



vec :: V2 Double
vec = V2 1 1


t1'' :: PhysicalDimension D ⊗ PhysicalDimension D
t1'' = Tensor $ V2 (V2 1 1) (V2 1 0)


exMap :: V2 Double +> V2 Double
exMap = coerce t1''

rep2 :: NAT GroupR (LinearMap Double) (SS V1 V1) (SS V1 V1)
rep2 = lfun $ \(SS (a,b)) -> SS (a,b)

newtype SS a b c = SS (a c, b c)
newtype S a b = S (a,b)

instance (LinearSpace a, LinearSpace b, Scalar a ~ Scalar b) => AdditiveGroup (S a b) where
    zeroV = S (zeroV, zeroV)
    S (a,b) ^+^ S (c,d) = S (a ^+^ c, b ^+^ d)
    negateV (S (a,b)) = S (negateV a, negateV b)

instance (LinearSpace a, LinearSpace b, Scalar a ~ Scalar b) => VectorSpace (S a b) where
    type Scalar (S a b) = Scalar a
    s *^ (S (a,b)) = S (s *^ a, s *^ b)

instance (LinearSpace a, LinearSpace b, Scalar a ~ Scalar b, HasBasis a, HasBasis b) => HasBasis (S a b) where
    type Basis (S a b) = Either (Basis a) (Basis b)
    decompose' (S (v1,v2)) = \case
        Left a -> decompose' v1 a
        Right b -> decompose' v2 b
    decompose (S (v1, v2))= l ++ r where
        l = first Left <$> decompose v1 -- decompose v1 ++ decompose v2 
        r = first Right <$> decompose v2
    basisValue = \case
        Left a -> S (basisValue a, zeroV)
        Right b -> S (zeroV, basisValue b)

-- instance (LinearSpace a, LinearSpace b, Scalar a ~ Scalar b, HasBasis a, HasBasis b) => LinearSpace (S a b) where
--     type DualVector (S a b) = S (DualVector a) (DualVector b)
--     dualSpaceWitness = undefined
--     linearId = undefined
--     idTensor = undefined
--     sampleLinearFunction = undefined
--     toLinearForm = undefined

--     fromLinearForm = undefined

--     coerceDoubleDual = undefined

--     trace = undefined

--     contractTensorMap = undefined

--     contractMapTensor = undefined

--     contractTensorFn = undefined

--     contractLinearMapAgainst = undefined

--     applyDualVector = undefined

--     applyLinear = undefined

--     composeLinear = undefined

--     tensorId = undefined

--     applyTensorFunctional = undefined

--     applyTensorLinMap = undefined

--     -- useTupleLinearSpaceComponents = undefined

flipTensor :: (TensorSpace a, TensorSpace b, Scalar a ~ Scalar b) => (a ⊗ b) -> (b ⊗ a)
flipTensor = getLinearFunction (transposeTensor)

secondTensor :: forall a b c. (LinearSpace a, LinearSpace b, Scalar a ~ Scalar b, TensorSpace c, Scalar c ~ Scalar b) => (a -> b) -> (c ⊗ a) -> (c ⊗ b)
secondTensor f = getLinearFunction (getLinearFunction fmapTensor (lfun f))

firstTensor :: forall a b c. (LinearSpace a, LinearSpace b, Scalar a ~ Scalar b, TensorSpace c, Scalar c ~ Scalar b) => (a -> b) -> (a ⊗ c) -> (b ⊗ c)
firstTensor f = flipTensor . getLinearFunction (getLinearFunction fmapTensor (lfun f))  . flipTensor 

directSum :: Double
directSum = decompose' (S ((V2 1 1), (V1 0))) (Right (E _1))


directSum' :: Double
directSum' = decompose' ( V2 1 1, V1 0) (Right (E _1))

    -- ⊕

newtype T v a = T (v a ⊗ v a)

clebsh :: NAT GroupR (LinearMap Double) (T V2) V2
clebsh = lfun (\(T x) -> undefined)

cup :: LinearSpace a => DualVector a -> a -> Scalar a
cup = fromBilinear applyDualVector

decomposeF :: MPS Double 0 VP VB -> Basis (MPS Double 0 VP VB) -> Double
decomposeF mps@(MPS leftEnd rightEnd _) bs = cup @VP (applyF (rightEnd . leftEnd) b1) b2 where

    b1 = bs ^. _1 . to basisValue
    b2 = bs ^. _2 . to basisValue

decomposeF2 :: MPS Double 1 VP VB -> (E V2, E V2, E V2) -> Double
decomposeF2 mps@(MPS leftEnd rightEnd v) bs = j where -- cup @VP (applyF (rightEnd . leftEnd) b1) b2 where 

    middles :: V 1 (LinearMap Double VB VB)
    middles = fmap (`applyF` b2) v

    middle :: LinearMap Double VP (LinearMap Double VB VB)
    middle = fromV @V1 v ^. _1

    j = cup @VP (applyF rightEnd  (applyF (applyF middle b2 . leftEnd) b1)) b3

    b1 = bs ^. _1 . to basisValue
    b2 = bs ^. _2 . to basisValue
    b3 = bs ^. _3 . to basisValue

-- decomposeF2 :: MPS Double 1 VP VB -> (E V2, E V2, E V2) -> Double
-- decomposeF2 mps@(MPS a b _) bs = i' where -- decompose' (fromMPS mps) (vb1, vb2) where
--     ap :: V2 D
--     ap = basisValue (bs ^. _1)
--     j :: DualVector VP
--     j = getLinearFunction (getLinearFunction applyLinear (b C.. a)) ap
--     i :: DualVector VP -> VP -> Double
--     i = fromBilinear applyDualVector -- j (basisValue vb2)
--     i' = i j (basisValue (bs ^. _2))


fromMPS :: MPS Double 0 VP VB -> MultiTensor D VP 2
-- should I be using `applyNorm` to handle the mapping from VP to DualVector VP, and so on? I guess not important for Euclidean setting
fromMPS (MPS leftEnd rightEnd (V _)) = coerce $ rightEnd C.. leftEnd

fromMPS' :: MPS Double 1 VP VB -> MultiTensor D VP (1 GHC.TypeLits.+ 2)
-- should I be using `applyNorm` to handle the mapping from VP to DualVector VP, and so on? I guess not important for Euclidean setting
fromMPS' (MPS leftEnd rightEnd v@(V vecs)) = i where
    foo = vecs V.! 0
    b = fromMaybe undefined $ v ^? ix 0
    c :: (VP ⊗ VB) ⊗ VB
    c = coerce b
    d ::  (VB ⊗ VP) ⊗ VB
    d = firstTensor flipTensor c
    e :: VB ⊗ (VP ⊗ VB)
    e = coerce d
    f :: VP ⊗ (VP ⊗ VB)
    f =  coerce (coerce e C.. leftEnd :: VP +> (VP ⊗ VB))
    g :: (VP ⊗ VP) ⊗ VB 
    g = coerce f
    h :: (VP ⊗ VP) ⊗ VP
    h = coerce (rightEnd C.. (coerce g :: (VP ⊗ VP) +> VB))
    i :: MultiTensor D VP (3)
    i = coerce h 

fromMPSDep :: forall i . KnownNat i => Sing i -> MPS Double i VP VB -> MultiTensor D VP (i GHC.TypeLits.+ 2)
fromMPSDep sing mps = undefined where
    v = natVal @i Proxy
    -- v' = demote @i sing
    v' = fromSing sing 
    foo = case v' of 
        -- 0 -> fromMPS mps
        -- 1 -> undefined
        -- 2 -> fromMPS' mps
        _ -> undefined

-- contractTensor :: forall a b c. (LinearSpace a, LinearSpace b, Scalar a ~ Scalar b, Scalar b ~ Scalar c, TensorSpace a, TensorSpace b, TensorSpace c) => (a ⊗ b) -> (b ⊗ c) -> (a -+> c)
-- contractTensor f g =  ((coerce g :: b -+> c) C.. (coerce f :: a -+> b))

-- checkCoerce :: VP ⊗ VB
-- checkCoerce = fromList [[1 ,1, 1], [1 ,1, 1]]

-- middleArb :: Gen (V.Vector Double)
-- middleArb = arbitrary @(V.Vector Double)

-- m = generate middleArb

middle :: VP ⊗ VB ⊗ VB
middle = Tensor $ V2 (Tensor $ V3 (V3 3.3 4.1 5.2) (V3 6.1 7.2 8.3) (V3 9.1 10.2 11.3)) (Tensor $ V3 (V3 12.1 13.2 14.3) (V3 15.1 16.2 17.3) (V3 18.1 19.2 20.3))

toMPS :: VP ⊗ VP -> MPS Double 0 VP VB
toMPS tensor = MPS sv d (toV V0)

    where
        sv :: VP +> VB
        d :: VB +> VP
        (sv, d) = someSVDOperation tensor

        someSVDOperation = undefined -- I saw eigendecomposition in the library, but not SVD

exampleMPS :: MPS Double 1 VP VB
exampleMPS = MPS (lfun $ const $ V3 1 1 1) (lfun $ const $ V2 1 1) (toV $ V1 $ coerce middle)

exampleMPS0 :: MPS Double 0 VP VB
exampleMPS0 = MPS (lfun $ const $ V3 1 1 1) (lfun $ const $ V2 1 1) (toV V0)

representMPS :: D
representMPS = decomposeF2 exampleMPS (E _1, E _2, E _1)

representMPS0 :: D
representMPS0 = decomposeF exampleMPS0 (E _1, E _2)

-- data TensorPower :: Nat -> * -> * where
--     None :: TensorPower 0 a
--     One :: a -> TensorPower 1 a 
--     -- Two :: (a ⊗ a) -> TensorPower 2 a
--     Many :: (a ⊗ TensorPower i a) -> TensorPower (i GHC.TypeLits.+ 1) a

type family MultiTensor (s :: Type) (v :: Type) (len :: Nat) where
  MultiTensor s v 0 = s
  MultiTensor s v 1 = v
  MultiTensor s v (i) = Tensor s v (MultiTensor s v (i - 1))
                     -- possibly need to split `vs` as `w ': ws` to make it unambiguous

multitensor :: MultiTensor D (V2 D) 2
multitensor = Tensor $ V2 (V2 1 1) (V2 1 1)

-- tpower :: TensorPower (2) (V2 D)
-- tpower = Many $ Tensor $ V2 (One $ V2 1 1) (One $ V2 1 1)

-- instance HasBasis (TensorPower i a) where
--     type Basis (TensorPower i a) = V i (E a)
--     decompose' (Many (Tensor a b)) (E _1, E _3) = (a, b)

-- representTensor = decompose' tpower (E _1, E _3)


-- representTensor = decompose' mps1 (E _1, E _3)

x1 :: LinearMap D (V2 D) (V3 D)
x1 = undefined

-- x2 :: LinearMap D (V2 D) (V2 D)
x2 :: LinearMap D (V3 D) (V2 D)
x2 = getLinearFunction adjoint $ x1 where
    -- foo :: Tensor D (V2 D) (V2 D)
    -- foo = Tensor $ getLinearMap x1 

type MPSUnit = BondDimension D ⊗ (PhysicalDimension D ⊗ BondDimension D)

contractMPS :: MPS Double i (PhysicalDimension D) (BondDimension D) -> D
contractMPS (MPS leftEnd rightEnd middles) = undefined

    where
        tp :: LinearMap D (DualVector (BondDimension D)) (DualVector (PhysicalDimension D))
        tp = undefined --getLinearFunction adjoint rightEnd

        -- baz :: LinearMap D (DualVector (PhysicalDimension D)) (DualVector (BondDimension D))
        baz :: LinearMap D (PhysicalDimension D) (V2 D)
        baz = undefined -- tp C.. leftEnd

        baz' :: PhysicalDimension D -+> V2 D
        baz' = undefined -- arr baz

        ban :: PhysicalDimension D -+> (V2 D -+> D)
        ban = undefined -- arr $ lfun (arr) C.. arr toLinearForm C.. baz

        -- bang :: PhysicalDimension D -+> (Multi 1 (V2 D) D)
        -- bang = lfun Single C.. ban

        result :: Multi 2 (PhysicalDimension D) (V0 D)
        result = Multi undefined




data Multi :: Nat -> * -> * -> * where
    Single   :: (a -+> b) -> Multi 1 a b
    Multi :: (a -+> Multi i a b) -> Multi (i GHC.TypeLits.+ 1) a b
    -- (:-:) :: a -> Vector n a -> Vector (S n) a

runMulti :: forall a b i. (Num' (Scalar a), LinearSpace a, LinearSpace b, Scalar b ~ Scalar a) => Multi i a b -> V i a -> b
runMulti (Single f) as = getLinearFunction (f) (foldr ( const) undefined as)
-- runMulti (M a multi) as = runMulti multi undefined
-- runMPS (M a b) = undefined 

-- example = runMulti (Single mps1') (toV $ V1 $ V2 1 1) 


-- check :: V 0 D
-- check = toV $ 3 * V0

-- data MPS :: [Nat] -> * where
--     Trivial   :: MPS '[] 
--     Single :: Sing i -> Sing j -> MPS '[i, j] 

exampleM :: Multi 2 (PhysicalDimension D) (BondDimension D)
exampleM = undefined -- M (V2 1 1) (Single mps1')


-- contraction2 :: PhysicalDimension D ⊗ (PhysicalDimension D ⊗ BondDimension D)
-- contraction2 = undefined




-- contraction1 :: Tensor   Float   (PhysicalDimension D)   (Tensor Float (PhysicalDimension D) (BondDimension D))
-- contraction1 = mps2 C.. mps1

-- dotp = contraction1 <.> contraction1

-- lm :: PhysicalDimension D ⊗ BondDimension D
-- lm =  getLinearFunction (getLinearFunction fmapTensor (LinearFunction $ \x -> -x)) t1


-- bas = length $ decompose $ getTensorProduct mps1 

-- foo = subbasisDimension $ entireBasis @(Tensor D (V2 D) (V3 D))


-- bar :: (V2 D, ZeroDim D)
-- bar = getLinearFunction attachUnit (V2 1 1)

-- -- Example of a dependently typed function that matches on a number and returns a bool
-- -- This function uses withKnownNat to work with type-level numbers
-- isZero :: forall n. KnownNat n => Bool
-- isZero = natVal @n Proxy == 0

-- -- Another example: check if a number is one
-- isOne :: forall n. KnownNat n => Bool
-- isOne = natVal @n Proxy == 1

-- -- Example usage with a type-level number
-- exampleCheck :: Bool
-- exampleCheck = isZero @0  -- Returns True

-- exampleOne :: Bool
-- exampleOne = isOne @1  -- Returns True

-- -- Example of a dependently typed function using singletons
-- -- This shows how to work with type-level numbers using KnownNat

-- -- Function that checks if a number is even
-- isEven :: forall n. KnownNat n => Bool
-- isEven = even (natVal @n Proxy)

-- -- Function that checks if a number is odd
-- isOdd :: forall n. KnownNat n => Bool
-- isOdd = odd (natVal @n Proxy)

-- -- Function that checks if a number is greater than a threshold
-- isGreaterThan :: forall n threshold. (KnownNat n, KnownNat threshold) => Bool
-- isGreaterThan = natVal @n Proxy > natVal @threshold Proxy

-- -- Example usage
-- exampleEven :: Bool
-- exampleEven = isEven @4  -- True

-- exampleOdd :: Bool
-- exampleOdd = isOdd @3  -- True

-- exampleGreater :: Bool
-- exampleGreater = isGreaterThan @5 @2  -- True



-- Z2 graded vector space
data Z2Graded (n :: Nat) (m :: Nat) a = Z2Graded