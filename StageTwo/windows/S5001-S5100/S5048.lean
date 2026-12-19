import Direct300.Schedule

namespace Direct300.S5048

def slice : Slice := ⟨17782859522, 17786221130, 58765830934, 58777474882, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210101 := by decide +kernel

def plan : Schedule 17782859522 17786221130 58765830934 58777474882 :=
  .leaf slice bounds.1

end Direct300.S5048
