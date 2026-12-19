import Direct300.Schedule

namespace Direct300.S8636

def slice : Slice := ⟨29692166115, 29695450367, 100544321403, 100555965350, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205266 := by decide +kernel

def plan : Schedule 29692166115 29695450367 100544321403 100555965350 :=
  .leaf slice bounds.1

end Direct300.S8636
