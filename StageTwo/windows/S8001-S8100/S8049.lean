import Direct300.Schedule

namespace Direct300.S8049

def slice : Slice := ⟨27761423794, 27764717989, 93709323101, 93720967050, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205888 := by decide +kernel

def plan : Schedule 27761423794 27764717989 93709323101 93720967050 :=
  .leaf slice bounds.1

end Direct300.S8049
