import Direct300.Schedule

namespace Direct300.S5976

def slice : Slice := ⟨20890636952, 20893973867, 69571415984, 69583059934, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208558 := by decide +kernel

def plan : Schedule 20890636952 20893973867 69571415984 69583059934 :=
  .leaf slice bounds.1

end Direct300.S5976
