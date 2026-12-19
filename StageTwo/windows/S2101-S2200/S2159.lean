import Direct300.Schedule

namespace Direct300.S2159

def slice : Slice := ⟨7911296324, 7914788168, 25124116331, 25135761341, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218241 := by decide +kernel

def plan : Schedule 7911296324 7914788168 25124116331 25135761341 :=
  .leaf slice bounds.1

end Direct300.S2159
