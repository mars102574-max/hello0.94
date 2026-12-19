import Direct300.Schedule

namespace Direct300.S0908

def slice : Slice := ⟨3468536345, 3472167100, 10559938922, 10571570890, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 226923 := by decide +kernel

def plan : Schedule 3468536345 3472167100 10559938922 10571570890 :=
  .leaf slice bounds.1

end Direct300.S0908
