
{-# LANGUAGE ConstraintKinds #-}
{-# LANGUAGE QuantifiedConstraints #-}
{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE ViewPatterns #-}
{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE TypeOperators #-}
{-# LANGUAGE TypeInType #-}
{-# LANGUAGE TypeFamilies #-}
{-# LANGUAGE RecursiveDo #-}
{-# LANGUAGE UnicodeSyntax #-}
{-# LANGUAGE LinearTypes #-}
{-# OPTIONS_GHC -Wno-incomplete-patterns -Wno-overlapping-patterns #-}
{-# LANGUAGE InstanceSigs #-}
{-# LANGUAGE GADTs #-}

module Math.Indices where

import "constrained-categories" Control.Category.Constrained
import qualified "linear-smc" Control.Category.Constrained as LSC
import Control.Category.Tensors (tensorEmbed, R, tensorEval, Group, (⋆), contract, Dual)
import Math.LinearMap.Category
import Control.Category.Linear (P)
import GHC.Base (coerce)
import Control.Arrow.Constrained (EnhancedCat(arr))
import Linear hiding (adjoint)
import Data.MemoTrie 
import Linear.V
import Data.Type.Natural (Nat)
-- import Data.Dual (Dual)

type LF = LinearFunction Double
type LM = LinearMap Double

instance HasTrie (V2 Double ) where
  -- type a :->: b = (a,b)
  untrie = undefined
  trie = undefined
  enumerate = undefined
  
instance HasTrie (V3 Double )

instance LSC.Category LM where
  type Obj LM = HasTrie
instance LSC.Category LF where
  type Obj LF = HasTrie
  id = undefined
  g ∘ f = undefined
    -- tabulate (\i j ->  summation
    --                              (\k -> f!(i,k)  *  g!(k,j)))   -- matrix multiplication

instance LSC.ProdObj HasTrie

instance HasTrie x => HasTrie (Dual x)

instance LSC.Monoidal LF where
instance LSC.Monoidal LM where
--   LF f × LF g = tabulate (\(a,c) (b,d) -> f ! (a,b) * g ! (c,d)) -- kroneckerProduct
  unitor = undefined
--   unitor' = tabulate (\(y,()) x -> delta x y)
--   assoc = tabulate  (\  ((x,y),z) (x',(y',z')) ->
--                         delta ((x,y),z) ((x',y'),z'))
--   assoc' = tabulate  (\  (x',(y',z')) ((x,y),z) ->
--                          delta ((x,y),z) ((x',y'),z'))
--   swap = tabulate $ \(x,y) (y',x') -> delta (x,y) (x',y')

type Source = V2 Double
type Target = V2 Double
type Bond = V3 Double
type Physical = V2 Double

ex0 :: LF Source Target
ex0 = undefined

embeddedT :: HasTrie r => P LF r Source ⊸ P LF r (Dual Target) ⊸ R LF r
embeddedT = tensorEmbed ex0

m :: (P LF r Source ⊸ P LF r (Dual Target) ⊸ R LF r)
m  = undefined -- tensorEmbed n 

n :: Bool -+> Bool
n = undefined

instance Group (LF a b) where
instance Group (LM a b) where

instance LSC.Autonomous (LF) where
instance LSC.Autonomous (LM) where

instance LSC.AutonomousObj HasTrie


matrixMultiplication :: LF Source Target
matrixMultiplication = tensorEval $ \i j -> contract (\dk k ->  m i dk ⋆ m k j )


ex1 :: LinearMap Double Source Target
ex1 = arr matrixMultiplication

data MPS :: * -> Nat -> * -> * -> * where
    MPS :: (LinearMap s p b) -> (LinearMap s p b) -> V i (LinearMap s p (LinearMap s b b))  -> MPS s i p b
fromMPS (MPS f1 f2 f3) = (f1, f2, f3)


mps :: MPS Double 0 Physical Bond
mps = undefined

-- applyF :: (LinearSpace v, TensorSpace w, Scalar v ~ Scalar w) => LinearMap (Scalar v) v w -> v -> w
-- applyF = fromBilinear applyLinear

instance (HasTrie a, HasTrie b) => HasTrie (LM a b)

ex5 :: LM Physical (LM Bond Bond) -> Double
ex5 f = undefined where 
  f1 :: HasTrie r => P LM r Physical ⊸ P LM r (Dual (LM Bond Bond)) ⊸ R LM r
  f1 = tensorEmbed f
  -- f2 :: HasTrie r => P LM r Physical ⊸ P LM r (Dual (LM Bond Bond)) ⊸ R LM r

-- monoidalOp :: ((LM Physical (Bond, Bond)) -> ((LM Physical (Bond, Bond)) -> ((LM Physical (Bond, Bond)))))
-- monoidalOp part1 part2 = undefined where
--   f1 :: HasTrie r => P LM r Physical ⊸ P LM r (Dual (Bond, Bond)) ⊸ R LM r
--   f1 = tensorEmbed part1

ex2 :: LM Physical Physical
ex2 = conv  where
  (f1, f2, f3) = fromMPS mps 
  f1' :: HasTrie r => P LM r Physical ⊸ P LM r (Dual Bond) ⊸ R LM r
  f1' = tensorEmbed f1
  f2'' :: LM Bond Physical
  f2'' = getLinearFunction adjoint f2 
  f2' :: HasTrie r => P LM r Bond ⊸ P LM r (Dual Physical) ⊸ R LM r
  f2' = tensorEmbed f2''
  combined :: HasTrie r => P LM r Physical ⊸ P LM r (Dual Physical) ⊸ R LM r
  combined i j = contract (\dk k -> f2' k j ⋆ f1' i dk)

  conv :: LM Physical Physical
  conv = tensorEval combined




-- type MPS a = forall r. HasTrie r => (
--     P LF r a ⊸ R LF r,
--     [P LF r a ⊸ P LF r (Dual a) ⊸ R LF r],
--     P LF r (Dual a) ⊸ R LF r)


-- mps :: MPS Source
-- mps = (
--     undefined,
--     [\i j -> contract (\dk k -> m k j ⋆ m i dk)],
--     undefined)

-- data MPS :: * -> Nat -> * -> * -> * where
--     MPS :: (LinearMap s p b) -> (LinearMap s b p) -> V i (LinearMap s p (LinearMap s b b))  -> MPS s i p b

-- n :: Bool -> Bool -> COMPLEX
-- n True True = -vsq2
-- -- m True False = 0
-- -- m False True = 0
-- n False False = -vsq2
-- n _ _       =  0

-- matrixMultiplication :: U Bool Bool
-- matrixMultiplication = tensorEval $ \i j -> contract (\dk k -> m k j ⋆ m i dk)

-- raise vector to trivial linear map
-- named indices
-- mps representation: clamping
-- category of representations
