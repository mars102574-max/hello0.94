import Direct300.Schedule

namespace Direct300.S5047

def slice : Slice := ⟨17779497885, 17782859522, 58754186986, 58765830934, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210103 := by decide +kernel

def plan : Schedule 17779497885 17782859522 58754186986 58765830934 :=
  .leaf slice bounds.1

end Direct300.S5047
