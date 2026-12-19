import Direct300.Schedule

namespace Direct300.S1669

def slice : Slice := ⟨6190615952, 6194149139, 19418061713, 19429706720, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 220825 := by decide +kernel

def plan : Schedule 6190615952 6194149139 19418061713 19429706720 :=
  .leaf slice bounds.1

end Direct300.S1669
