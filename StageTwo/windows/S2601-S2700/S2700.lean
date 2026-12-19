import Direct300.Schedule

namespace Direct300.S2700

def slice : Slice := ⟨9790507766, 9793964459, 31424066431, 31435711440, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216044 := by decide +kernel

def plan : Schedule 9790507766 9793964459 31424066431 31435711440 :=
  .leaf slice bounds.1

end Direct300.S2700
