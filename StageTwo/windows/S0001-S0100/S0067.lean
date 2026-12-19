import Direct300.Schedule

namespace Direct300.S0067

def slice : Slice := ⟨290945533, 295021328, 771020874, 782475150, 11454276⟩

theorem bounds : slice.Valid ∧ slice.pages = 254738 := by decide +kernel

def plan : Schedule 290945533 295021328 771020874 782475150 :=
  .leaf slice bounds.1

end Direct300.S0067
