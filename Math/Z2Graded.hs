{-# LANGUAGE DataKinds #-}
{-# LANGUAGE KindSignatures #-}
{-# LANGUAGE GADTs #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE DeriveFunctor #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE TypeFamilies #-}

module Math.Z2Graded
  ( -- * Objects (vectors in a Z2-graded space)
    Z2Graded(..)

    -- * Linear maps between fixed-size vectors
  , Lin(..)
  , idLin
  , compLin

    -- * Even intertwiners (degree-preserving morphisms)
  , Z2Hom(..)
  , idZ2
  , compZ2
  , applyZ2
  ) where

import GHC.TypeNats (Nat)
-- import qualified Data.Vector.Sized as VS
import qualified Linear.V as V
import Linear (V2(..))
import "constrained-categories" Control.Category.Constrained (Category(..))
import Prelude hiding ((.), id)

--------------------------------------------------------------------------------
-- Objects: vectors in V = V0 ⊕ V1
--------------------------------------------------------------------------------

-- | A value of type @Z2Graded n m a@ is a vector living in a Z2-graded space
--   with even part dimension n and odd part dimension m over scalars a.
--
--   Think: V0 ≅ a^n, V1 ≅ a^m, and V = V0 ⊕ V1.
data Z2Graded (n :: Nat) (m :: Nat) a = Z2Graded
  { evenPart :: V.V n a
  , oddPart  :: V.V m a
  }
  deriving (Functor)

deriving instance (Show a) => Show (Z2Graded n m a)
deriving instance (Eq a)   => Eq   (Z2Graded n m a)

--------------------------------------------------------------------------------
-- Linear maps between fixed-size vectors
--------------------------------------------------------------------------------

-- | A linear map from a^n to a^p (we represent it operationally as a function).
--   If you later want matrices, you can swap this out for a matrix type.
newtype Lin (n :: Nat) (p :: Nat) a = Lin
  { runLin :: V.V n a -> V.V p a
  }

idLin :: Lin n n a
idLin = Lin id

compLin :: Lin p q a -> Lin n p a -> Lin n q a
compLin (Lin g) (Lin f) = Lin (g . f)

--------------------------------------------------------------------------------
-- Morphisms: even intertwiners (block-diagonal)
--------------------------------------------------------------------------------

-- | An "object" in Rep(Z2) can be indexed by its graded dimensions.
type Obj = (Nat, Nat)

data Z2Hom a (v :: Obj) (w :: Obj) where
  Z2Hom :: Lin n p a -> Lin m q a -> Z2Hom a '(n,m) '(p,q)

applyZ2 :: Z2Hom a '(n,m) '(p,q) -> Z2Graded n m a -> Z2Graded p q a
applyZ2 (Z2Hom (Lin f0) (Lin f1)) (Z2Graded v0 v1) =
  Z2Graded (f0 v0) (f1 v1)

idZ2 :: Z2Hom a '(n,m) '(n,m)
idZ2 = Z2Hom idLin idLin

compZ2
  :: Z2Hom a '(p,q) '(r,s)
  -> Z2Hom a '(n,m) '(p,q)
  -> Z2Hom a '(n,m) '(r,s)
compZ2 (Z2Hom g0 g1) (Z2Hom f0 f1) =
  Z2Hom (compLin g0 f0) (compLin g1 f1)

instance Category (Z2Hom a) where
  -- type Object (Z2Hom a) = Obj
  id :: Object (Z2Hom a1) a2 => Z2Hom a1 a2 a2
  id = undefined
  -- (.) = compZ2

example :: Z2Graded 2 2 Double
example = Z2Graded (V.toV $ V2 1 1 ) (V.toV $ V2 1 1 )

exampleHom :: Z2Hom Double '(2,2) '(2,2)
exampleHom = Z2Hom (Lin $ \v -> V.toV $ V2 1 1 ) (Lin $ \v -> V.toV $ V2 1 1 )