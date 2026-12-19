import Direct300.Schedule

namespace Direct300.S7082

def slice : Slice := ⟨24567318123, 24570630547, 82449624025, 82461267974, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207027 := by decide +kernel

def plan : Schedule 24567318123 24570630547 82449624025 82461267974 :=
  .leaf slice bounds.1

end Direct300.S7082
