import Direct300.Schedule

namespace Direct300.S8863

def slice : Slice := ⟨30437277144, 30440557747, 103187497917, 103199141867, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205038 := by decide +kernel

def plan : Schedule 30437277144 30440557747 103187497917 103199141867 :=
  .leaf slice bounds.1

end Direct300.S8863
