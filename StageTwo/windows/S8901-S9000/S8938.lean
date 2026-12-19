import Direct300.Schedule

namespace Direct300.S8938

def slice : Slice := ⟨30683278509, 30686557929, 104060794122, 104072438073, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 204964 := by decide +kernel

def plan : Schedule 30683278509 30686557929 104060794122 104072438073 :=
  .leaf slice bounds.1

end Direct300.S8938
