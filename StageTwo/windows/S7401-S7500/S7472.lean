import Direct300.Schedule

namespace Direct300.S7472

def slice : Slice := ⟨25857659431, 25860964196, 86990764294, 87002408242, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206548 := by decide +kernel

def plan : Schedule 25857659431 25860964196 86990764294 87002408242 :=
  .leaf slice bounds.1

end Direct300.S7472
