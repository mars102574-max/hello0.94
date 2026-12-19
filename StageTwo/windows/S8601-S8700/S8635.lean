import Direct300.Schedule

namespace Direct300.S8635

def slice : Slice := ⟨29688881845, 29692166115, 100532677452, 100544321403, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205267 := by decide +kernel

def plan : Schedule 29688881845 29692166115 100532677452 100544321403 :=
  .leaf slice bounds.1

end Direct300.S8635
