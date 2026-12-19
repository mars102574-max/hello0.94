import Direct300.Schedule

namespace Direct300.S2585

def slice : Slice := ⟨9392597429, 9396060910, 30084890348, 30096535357, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 216468 := by decide +kernel

def plan : Schedule 9392597429 9396060910 30084890348 30096535357 :=
  .leaf slice bounds.1

end Direct300.S2585
