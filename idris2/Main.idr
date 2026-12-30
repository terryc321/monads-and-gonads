
-- load the file emacs C-c C-l

module Main

data Day = Mon
         | Tue
         | Wed
         | Thu
         | Fri        
         | Sat
         | Sun
          
          
Eq Day where
  Mon == Mon  = True
  Tue == Tue  = True
  Wed == Wed  = True
  Thu == Thu  = True
  Fri == Fri  = True
  Sat == Sat  = True
  Sun == Sun  = True
  _   == _    = False
            
         
-- monday is same as any other monday          
monEqMon : Mon == Mon = True
monEqMon = Refl

-- Maybe type  similar to option
-- Just "YES"
-- Nothing 

nextDay : Day -> Day
nextDay Mon = Tue
nextDay Tue = Wed
nextDay Wed = Thu
nextDay Thu = Fri
nextDay Fri = Sat
nextDay Sat = Sun
nextDay Sun = Mon


parseDay : String -> Maybe Day
parseDay "Mon" = Just Mon
parseDay "Tue" = Just Tue
parseDay "Wed" = Just Wed
parseDay "Thu" = Just Thu
parseDay "Fri" = Just Fri
parseDay "Sat" = Just Sat
parseDay "Sun" = Just Sun
parseDay _     = Nothing

-- lets now see if we can make the Maybe monad do its thing
nextDayFromStr : String -> Maybe Day
nextDayFromStr s = parseDay s >>= (\d => Just (nextDay d))

nextDayFromStr' : String -> Maybe Day
nextDayFromStr' s = do
  d <- parseDay s
  pure (nextDay d)

-- too generic??
-- nextEqNext : (s : String) -> nextDayFromStr s == nextDayFromStr' s = True
-- nextEqNext = Refl

monNextEq : nextDayFromStr "Mon" == nextDayFromStr' "Mon" = True
monNextEq = Refl

-- can i say for s : String in list ["Mon","Tue","Wed","Thu","Fri","Sat", "Sun"]
-- then nextDayFrom s == nextDayFromStr' s = True
-- daysNextEq : (s : String) -> nextDayFromStr "Mon" == nextDayFromStr' "Mon" = True
-- daysNextEq = ?

checkDays : List Bool
checkDays = map (\s => nextDayFromStr s == nextDayFromStr' s)
                ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun" , "Holiday" , ""]

--allDaysOk : Bool
allDaysOk : (Prelude.all Prelude.Basics.id Main.checkDays) = True
allDaysOk = Refl


data Tree a = Leaf a
              | Node (Tree a) (Tree a)

Functor Tree where
    map f (Leaf x)   = Leaf (f x)
    map f (Node l r) = Node (map f l) (map f r)                              

--mapId : {a : Type} -> (t : Tree a) -> map id t = t
mapId : (t : Tree a) -> map Prelude.Basics.id t = t
mapId (Leaf x) = Refl
mapId (Node x y) = rewrite mapId x in 
                   rewrite mapId y in Refl

-- mapId (Leaf x) = Refl
-- mapId (Node l r) =
--     rewrite mapId l in
--     rewrite mapId r in
--     Refl
    
    
-- -- composition law : map (f o g) t = map f (map g t)   
-- -- (f o g)(x)  means f ( g x ) 
-- -- map (f o g)(x) = map f ( map g x )
-- -- map  f (g x)) = map f ( map g x )
-- 
-- the dot is function composition , f . g = \x => f ( g x)  
-- read as f after g 
mapCompose : (f : b -> c) ->
             (g : a -> b) ->
             (t : Tree a) ->
             map (f . g) t = map f (map g t)

mapCompose f g (Leaf x) = Refl

mapCompose f g (Node x y) = rewrite mapCompose f g x in 
                            rewrite mapCompose f g y in 
                            Refl

{-
Proof by structural induction on a recursive datatype                                                         
Consider the mathematical structure:
1. Prove \(P(Leaf\ x)\) for every x.
2. Assuming \(P(x)\) and \(P(y)\), prove \(P(Node\ x\ y)\).
That establishes \(P(t)\) for every finite tree.
-}

-- 
-- mapCompose f g (Leaf x) = Refl
-- 
-- mapCompose f g (Node l r) =
--     rewrite mapCompose f g l in
--     rewrite mapCompose f g r in
--     Refl
    
        
                
    
    





