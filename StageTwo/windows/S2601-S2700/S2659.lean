import Direct300.Schedule

namespace Direct300.S2659

def slice : Slice := ⟨9648733429, 9652192506, 30946621045, 30958266056, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 216193 := by decide +kernel

def plan : Schedule 9648733429 9652192506 30946621045 30958266056 :=
  .leaf slice bounds.1

end Direct300.S2659
