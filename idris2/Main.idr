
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





