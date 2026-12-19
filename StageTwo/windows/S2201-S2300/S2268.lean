import Direct300.Schedule

namespace Direct300.S2268

def slice : Slice := ⟨8291482173, 8294966214, 26393422359, 26405067367, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 217753 := by decide +kernel

def plan : Schedule 8291482173 8294966214 26393422359 26405067367 :=
  .leaf slice bounds.1

end Direct300.S2268
