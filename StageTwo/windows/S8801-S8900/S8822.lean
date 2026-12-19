import Direct300.Schedule

namespace Direct300.S8822

def slice : Slice := ⟨30302758745, 30306040000, 102710095991, 102721739941, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205079 := by decide +kernel

def plan : Schedule 30302758745 30306040000 102710095991 102721739941 :=
  .leaf slice bounds.1

end Direct300.S8822
