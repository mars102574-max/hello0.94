import Direct300.Schedule

namespace Direct300.S5555

def slice : Slice := ⟨19483579145, 19486926705, 64669313284, 64680957231, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209223 := by decide +kernel

def plan : Schedule 19483579145 19486926705 64669313284 64680957231 :=
  .leaf slice bounds.1

end Direct300.S5555
