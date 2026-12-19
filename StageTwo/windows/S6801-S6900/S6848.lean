import Direct300.Schedule

namespace Direct300.S6848

def slice : Slice := ⟨23791648169, 23794965411, 79724939865, 79736583814, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207328 := by decide +kernel

def plan : Schedule 23791648169 23794965411 79724939865 79736583814 :=
  .leaf slice bounds.1

end Direct300.S6848
