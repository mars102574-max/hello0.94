import Direct300.Schedule

namespace Direct300.S6501

def slice : Slice := ⟨22639275117, 22642599843, 75684489421, 75696133370, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207796 := by decide +kernel

def plan : Schedule 22639275117 22642599843 75684489421 75696133370 :=
  .leaf slice bounds.1

end Direct300.S6501
