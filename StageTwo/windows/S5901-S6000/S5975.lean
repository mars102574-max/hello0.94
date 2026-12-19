import Direct300.Schedule

namespace Direct300.S5975

def slice : Slice := ⟨20887300012, 20890636952, 69559772033, 69571415984, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208559 := by decide +kernel

def plan : Schedule 20887300012 20890636952 69559772033 69571415984 :=
  .leaf slice bounds.1

end Direct300.S5975
