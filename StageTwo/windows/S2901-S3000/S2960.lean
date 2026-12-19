import Direct300.Schedule

namespace Direct300.S2960

def slice : Slice := ⟨10687371475, 10690813916, 34451768884, 34463413892, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215153 := by decide +kernel

def plan : Schedule 10687371475 10690813916 34451768884 34463413892 :=
  .leaf slice bounds.1

end Direct300.S2960
