import Direct300.Schedule

namespace Direct300.S0306

def slice : Slice := ⟨1234276983, 1238113291, 3554776732, 3566436997, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 239770 := by decide +kernel

def plan : Schedule 1234276983 1238113291 3554776732 3566436997 :=
  .leaf slice bounds.1

end Direct300.S0306
