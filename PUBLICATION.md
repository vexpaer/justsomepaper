# Publication and versioning

1. Add or update the corresponding directory under `papers/`, keeping the manuscript, source, proof, license, citation metadata and replay instructions together. Update the root README's result, release and verification index and maintain priority and prior-work assessments in [PRIORITY.md](PRIORITY.md).
2. Run that paper's CI and record the exact verified commit.
3. Create a paper-specific release tag (`<paper-id>-v<major>.<minor>.<patch>`) and attach a paper-only ZIP plus the PDF. Do not move already published tags.
4. For a new paper, create a separate Zenodo upload with resource type Publication / Preprint. Use the paper's `.zenodo.json` as metadata guidance, upload the paper PDF and paper-only ZIP, and publish to obtain its own DOI.
5. For revisions of the same paper, use New version in its existing Zenodo record. For a different paper, create a new record. After publication, add the version DOI to [ZENODO.md](ZENODO.md) and the paper's README and CITATION.cff. Record the concept DOI separately when known; never infer it from the version DOI. If a Zenodo version differs from a GitHub release version, label each explicitly. Add the matching version DOI to the release description when possible.

The automatic GitHub integration archives releases at repository level, not individual directories. Different tags within one repository do not reliably create independent concept records for unrelated papers. Leave automatic integration disabled for this collection if separate paper DOIs are desired.

Existing repositories with published DOI or external citations should remain accessible, or be migrated with an explicit provenance/redirect plan. Do not delete already-cited source repositories simply to consolidate organization.
