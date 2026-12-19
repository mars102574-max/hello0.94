import Direct300.Schedule

namespace Direct300.S0080

def slice : Slice := ⟨343695911, 347733860, 919926465, 931380741, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 252372 := by decide +kernel

def plan : Schedule 343695911 347733860 919926465 931380741 :=
  .leaf slice bounds.1

end Direct300.S0080
