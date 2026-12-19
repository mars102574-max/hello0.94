import Direct300.Schedule

namespace Direct300.S6969

def slice : Slice := ⟨24192883201, 24196197930, 81133857741, 81145501692, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 207171 := by decide +kernel

def plan : Schedule 24192883201 24196197930 81133857741 81145501692 :=
  .leaf slice bounds.1

end Direct300.S6969
