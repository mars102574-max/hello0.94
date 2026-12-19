import Direct300.Schedule

namespace Direct300.S7200

def slice : Slice := ⟨24958045425, 24961355485, 83823610055, 83835254005, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206879 := by decide +kernel

def plan : Schedule 24958045425 24961355485 83823610055 83835254005 :=
  .leaf slice bounds.1

end Direct300.S7200
