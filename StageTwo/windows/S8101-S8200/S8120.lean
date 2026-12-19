import Direct300.Schedule

namespace Direct300.S8120

def slice : Slice := ⟨27995268043, 27998560995, 94536043508, 94547687459, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205810 := by decide +kernel

def plan : Schedule 27995268043 27998560995 94536043508 94547687459 :=
  .leaf slice bounds.1

end Direct300.S8120
