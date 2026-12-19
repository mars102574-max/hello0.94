import Direct300.Schedule

namespace Direct300.S6684

def slice : Slice := ⟨23247334219, 23250654945, 77815332164, 77826976110, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 207546 := by decide +kernel

def plan : Schedule 23247334219 23250654945 77815332164 77826976110 :=
  .leaf slice bounds.1

end Direct300.S6684
