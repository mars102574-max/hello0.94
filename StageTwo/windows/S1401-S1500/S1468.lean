import Direct300.Schedule

namespace Direct300.S1468

def slice : Slice := ⟨5478376372, 5481930530, 17077414816, 17089059825, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 222135 := by decide +kernel

def plan : Schedule 5478376372 5481930530 17077414816 17089059825 :=
  .leaf slice bounds.1

end Direct300.S1468
