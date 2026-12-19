import Direct300.Schedule

namespace Direct300.S7352

def slice : Slice := ⟨25460948272, 25464255347, 85593490364, 85605134315, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206693 := by decide +kernel

def plan : Schedule 25460948272 25464255347 85593490364 85605134315 :=
  .leaf slice bounds.1

end Direct300.S7352
