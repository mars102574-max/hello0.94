import Direct300.Schedule

namespace Direct300.S8754

def slice : Slice := ⟨30079595938, 30082878280, 101918307433, 101929951380, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205147 := by decide +kernel

def plan : Schedule 30079595938 30082878280 101918307433 101929951380 :=
  .leaf slice bounds.1

end Direct300.S8754
