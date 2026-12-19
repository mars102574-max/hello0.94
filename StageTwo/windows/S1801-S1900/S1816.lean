import Direct300.Schedule

namespace Direct300.S1816

def slice : Slice := ⟨6708981764, 6712501289, 21129878097, 21141523105, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 219971 := by decide +kernel

def plan : Schedule 6708981764 6712501289 21129878097 21141523105 :=
  .leaf slice bounds.1

end Direct300.S1816
