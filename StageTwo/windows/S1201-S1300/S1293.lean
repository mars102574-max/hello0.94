import Direct300.Schedule

namespace Direct300.S1293

def slice : Slice := ⟨4854594366, 4858169510, 15039538166, 15051183177, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 223447 := by decide +kernel

def plan : Schedule 4854594366 4858169510 15039538166 15051183177 :=
  .leaf slice bounds.1

end Direct300.S1293
