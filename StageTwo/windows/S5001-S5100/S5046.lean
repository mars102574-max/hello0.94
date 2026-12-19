import Direct300.Schedule

namespace Direct300.S5046

def slice : Slice := ⟨17776136218, 17779497885, 58742543034, 58754186986, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210105 := by decide +kernel

def plan : Schedule 17776136218 17779497885 58742543034 58754186986 :=
  .leaf slice bounds.1

end Direct300.S5046
