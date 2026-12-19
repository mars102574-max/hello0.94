import Direct300.Schedule

namespace Direct300.S4239

def slice : Slice := ⟨15053105231, 15056493084, 49345735941, 49357380951, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 211741 := by decide +kernel

def plan : Schedule 15053105231 15056493084 49345735941 49357380951 :=
  .leaf slice bounds.1

end Direct300.S4239
