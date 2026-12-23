import RowControls
open Prediction

example : Prediction.RowTarget := Prediction.compatible

#check @Prediction.compatible
#print Prediction.RowTarget
#print axioms Prediction.compatible
#check @Prediction.absent_arm
#print axioms Prediction.absent_arm
#check @Prediction.forced_tie
#print axioms Prediction.forced_tie
#check @Prediction.split_tie
#print axioms Prediction.split_tie
