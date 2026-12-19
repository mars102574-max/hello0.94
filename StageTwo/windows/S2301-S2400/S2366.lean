import Direct300.Schedule

namespace Direct300.S2366

def slice : Slice := ⟨8632592019, 8636069386, 27534633284, 27546278293, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217336 := by decide +kernel

def plan : Schedule 8632592019 8636069386 27534633284 27546278293 :=
  .leaf slice bounds.1

end Direct300.S2366
