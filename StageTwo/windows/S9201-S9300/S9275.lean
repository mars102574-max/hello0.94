import Direct300.Schedule

namespace Direct300.S9275

def slice : Slice := ⟨31787565248, 31790839479, 107984805071, 107996449023, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 204640 := by decide +kernel

def plan : Schedule 31787565248 31790839479 107984805071 107996449023 :=
  .leaf slice bounds.1

end Direct300.S9275
