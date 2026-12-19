import Direct300.Schedule

namespace Direct300.S8604

def slice : Slice := ⟨29587061401, 29590346177, 100171715021, 100183358971, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205299 := by decide +kernel

def plan : Schedule 29587061401 29590346177 100171715021 100183358971 :=
  .leaf slice bounds.1

end Direct300.S8604
