import Direct300.Schedule

namespace Direct300.S7718

def slice : Slice := ⟨26670063512, 26673363666, 89855175848, 89866819796, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206260 := by decide +kernel

def plan : Schedule 26670063512 26673363666 89855175848 89866819796 :=
  .leaf slice bounds.1

end Direct300.S7718
